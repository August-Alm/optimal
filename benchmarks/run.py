import csv
import os
from pathlib import Path
import shutil
import signal
from statistics import median
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = ROOT / "_build" / "benchmarks"
CASES = {"binary_trees": ["21"], "sudoku": [], "matrix_mult": ["128"]}
CONFIGS = [("Haskell", 1), ("OptML", 1), ("OptML", 4), ("OptML", 8)]
ROUNDS = 3


def build():
    ghc = shutil.which("ghc") or Path.home() / ".ghcup/bin/ghc"
    if not os.access(ghc, os.X_OK):
        sys.exit("Install GHC or put ghc on PATH.")
    subprocess.run([ghc, "--version"], check=True)
    subprocess.run(["opam", "exec", "--", "dune", "build", "bin/main.exe", "@stdlib"],
                   cwd=ROOT, check=True)
    default = ROOT / "_build/default"
    for name in CASES:
        objects = BUILD / name
        objects.mkdir(parents=True, exist_ok=True)
        subprocess.run([ghc, "-O2", "-outputdir", objects, HERE / f"haskell/{name}.hs",
                        "-o", BUILD / f"{name}-Haskell"], cwd=ROOT, check=True)
        subprocess.run([default / "bin/main.exe", "--native", "-l",
                        default / "stdlib/compiled/stdlib.olib", HERE / f"optml/{name}.opt",
                        BUILD / f"{name}-OptML"], cwd=ROOT, check=True)


def timeout(signum, frame):
    raise TimeoutError("benchmark exceeded 30 seconds")


def measure(name, language, workers):
    command = [str(BUILD / f"{name}-{language}"), *CASES[name]]
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("PINE_") and key != "GHCRTS"}
    if language == "OptML":
        env["PINE_WORKERS"] = str(workers)
    with tempfile.TemporaryFile() as output:
        redirect = [(os.POSIX_SPAWN_DUP2, output.fileno(), 1)]
        start = time.perf_counter()
        pid = os.posix_spawn(command[0], command, env, file_actions=redirect, setpgroup=0)
        try:
            signal.alarm(30)
            _, status, usage = os.wait4(pid, 0)
        except BaseException:
            os.killpg(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
            raise
        finally:
            signal.alarm(0)
        elapsed = time.perf_counter() - start
        if status:
            raise subprocess.CalledProcessError(os.waitstatus_to_exitcode(status), command)
        peak = usage.ru_maxrss / (2**20 if sys.platform == "darwin" else 1024)
        output.seek(0)
        return output.read(), elapsed, peak


def main():
    if sys.platform not in ("darwin", "linux"):
        sys.exit("This runner requires macOS or Linux.")
    build()
    os.chdir(HERE / "inputs")
    signal.signal(signal.SIGALRM, timeout)
    rows = []
    for name, args in CASES.items():
        expected = None
        samples = {config: [] for config in CONFIGS}
        for trial in range(ROUNDS + 1):
            offset = trial % len(CONFIGS)
            for config in CONFIGS[offset:] + CONFIGS[:offset]:
                output, elapsed, peak = measure(name, *config)
                if expected is None:
                    expected = output
                if not output or output != expected or (name == "sudoku" and not output.strip().isdigit()):
                    sys.exit(f"Invalid or mismatched output for {name} {config}: {output!r}")
                if trial:
                    samples[config].append((elapsed, peak))
                    rows.append([name, args[0] if args else "sudoku.txt", *config, trial,
                                 f"{elapsed:.6f}", f"{peak:.3f}"])
        for (language, workers), runs in samples.items():
            times, peaks = zip(*runs)
            print(f"{name:14} {language:8} {workers}  {median(times):.6f} s  {median(peaks):.2f} MiB")
    results = HERE / "results.csv"
    with results.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["benchmark", "input", "language", "workers", "trial", "wall_seconds", "peak_rss_mib"])
        writer.writerows(rows)
    print(f"Wrote {results}")


if __name__ == "__main__":
    main()