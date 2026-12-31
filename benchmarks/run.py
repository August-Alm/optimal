import csv
from math import exp, log
import os
from pathlib import Path
import random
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
MAX_ROUNDS = 8
TOLERANCE = 0.03
SEED = 20261231


def orders(rng):
    for _ in range(MAX_ROUNDS // 2):
        configs = CONFIGS.copy()
        rng.shuffle(configs)
        block = []
        for config in configs:
            variants = ["default"]
            if config[0] == "OptML":
                variants += ["unpacked", "repeat"]
                rng.shuffle(variants)
            block.extend((config, variant) for variant in variants)
        yield block
        yield block[::-1]


def interval(values):
    rng = random.Random(SEED)
    size = len(values)
    draws = sorted(median(rng.choices(values, k=size)) for _ in range(4000))
    return median(values), draws[99], draws[3899]


def comparison(samples, variant):
    ratios = [log(trial["default"][0] / trial[variant][0]) for trial in samples]
    return tuple(exp(value) - 1 for value in interval(ratios))


def stable(samples):
    for trials in samples.values():
        center, low, high = interval([trial["default"][0] for trial in trials])
        if max(center - low, high - center) > TOLERANCE * center:
            return False
        if "repeat" in trials[0]:
            _, low, high = comparison(trials, "repeat")
            if max(abs(low), abs(high)) > TOLERANCE:
                return False
            center, low, high = comparison(trials, "unpacked")
            if max(center - low, high - center) > TOLERANCE:
                return False
    return True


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


def measure(name, language, workers, variant="default", profile=None):
    command = [str(BUILD / f"{name}-{language}"), *CASES[name]]
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("PINE_") and key != "GHCRTS"}
    if language == "OptML":
        env["PINE_WORKERS"] = str(workers)
        if variant == "unpacked":
            env["PINE_PACK"] = "0"
    with tempfile.TemporaryFile() as output:
        redirect = [(os.POSIX_SPAWN_DUP2, output.fileno(), 1)]
        if profile is not None:
            env["PINE_PROFILE"] = "1"
            redirect.append((os.POSIX_SPAWN_DUP2, profile.fileno(), 2))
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
        return output.read(), elapsed, peak, usage.ru_utime + usage.ru_stime


def benchmark(name, args, rng, rows):
    expected = None
    samples = {config: [] for config in CONFIGS}

    def checked(config, variant, profile=None):
        nonlocal expected
        output, elapsed, peak, cpu = measure(name, *config, variant, profile)
        if expected is None:
            expected = output
        if not output or output != expected or (name == "sudoku" and not output.strip().isdigit()):
            sys.exit(f"Invalid or mismatched output for {name} {config} {variant}: {output[:120]!r}")
        return elapsed, peak, cpu

    for config in CONFIGS:
        checked(config, "default")
        if config[0] == "OptML":
            checked(config, "unpacked")

    for trial, order in enumerate(orders(rng), 1):
        for runs in samples.values():
            runs.append({})
        for position, (config, variant) in enumerate(order, 1):
            elapsed, peak, cpu = checked(config, variant)
            samples[config][-1][variant] = elapsed, peak, cpu
            rows.append([name, args[0] if args else "sudoku.txt", *config, trial,
                         f"{elapsed:.6f}", f"{peak:.3f}", variant, position,
                         f"{cpu:.6f}", f"{cpu / elapsed:.3f}"])
        if trial >= 4 and trial % 2 == 0:
            settled = stable(samples)
            print(f"{name}: round {trial}/{MAX_ROUNDS}, {'stable' if settled else 'noisy'}", flush=True)
            if settled:
                break

    for (language, workers), runs in samples.items():
        times, peaks, cpu = zip(*(run["default"] for run in runs))
        cores = median(used / wall for used, wall in zip(cpu, times))
        print(f"{name:14} {language:8} {workers}  {median(times):.6f} s  {median(peaks):.2f} MiB  {cores:.2f} CPUs")
        if language == "OptML":
            for label, variant in [("packing", "unpacked"), ("A/A", "repeat")]:
                change, low, high = comparison(runs, variant)
                print(f"  {label:7} {change:+.2%}  95% bootstrap [{low:+.2%}, {high:+.2%}]")

    for config in CONFIGS:
        if config[0] == "OptML":
            for variant in ("default", "unpacked"):
                path = BUILD / f"{name}-{config[1]}-{variant}.profile"
                with path.open("wb") as profile:
                    checked(config, variant, profile)


def main():
    if sys.platform not in ("darwin", "linux"):
        sys.exit("This runner requires macOS or Linux.")
    build()
    os.chdir(HERE / "inputs")
    signal.signal(signal.SIGALRM, timeout)
    rows = []
    rng = random.Random(SEED)
    for name, args in CASES.items():
        benchmark(name, args, rng, rows)
    results = HERE / "results.csv"
    with results.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["benchmark", "input", "language", "workers", "trial", "wall_seconds", "peak_rss_mib",
                 "variant", "position", "cpu_seconds", "cpu_per_wall"])
        writer.writerows(rows)
    print(f"Wrote {results}")
    print(f"Scheduler diagnostics: {BUILD}/*.profile")


if __name__ == "__main__":
    main()