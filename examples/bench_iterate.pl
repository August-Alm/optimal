use strict;
use warnings;
use File::Temp qw(tempdir);

my $work = tempdir(TMPDIR => 1, CLEANUP => 1);
my $compiler = "$work/_build/default/bin/main.exe";
delete $ENV{PINE_PROFILE};

sub build {
    system(@_) == 0 or die "Failed: @_\n";
}

sub read_all {
    my ($file) = @_;
    open my $input, '<', $file or die "$file: $!";
    local $/;
    return scalar <$input>;
}

sub generate {
    my ($file, $text) = @_;
    open my $output, '>', "$work/$file" or die $!;
    print {$output} $text;
    close $output or die $!;
}

build('cp', '-R', 'bin', 'lib', 'dune-project', $work);
mkdir "$work/PINE" or die $!;
build('cp', 'PINE/pine.c', glob('PINE/*.h'), "$work/PINE");
mkdir "$work/runtime" or die $!;
build('cp', 'runtime/operators.ml.in', glob('runtime/*.h'), "$work/runtime");
generate('runtime/operators.def', read_all('runtime/operators.def') .
    "\nCUSTOM(ITERATE, 67, Int, Int, Int, native_iterate)\n");
build('dune', 'build', '--root', $work, 'bin/main.exe');
my $driver = read_all('PINE/main.c');
$driver =~ s/%\.3f s/%.6f s/;
generate('main.c', $driver);
build('cc', '-O3', '-std=gnu11', '-pthread', '-IPINE', '-Iexamples', "-I$work/runtime",
    '-DPINE_EXTENSIONS="iterate.h"', "$work/main.c", 'PINE/pine.c', '-o', "$work/graph-runner", '-lm');

my $source = read_all('examples/map_parallel.opt');
$source =~ s/def iterate\b.*?(?=def transform\b)/external iterate : int -> int -> int = "ITERATE"\n\n/s
    or die "Missing iterate definition\n";
generate('hybrid.opt', $source);
build($compiler, 'examples/map_parallel.opt', "$work/graph.pine");
build($compiler, "$work/hybrid.opt", "$work/hybrid.pine");
build('dune', 'exec', 'optimal', '--', '--native', 'examples/map_parallel.opt', "$work/native");
build('ocamlopt', '-O3', '-I', '+unix', '-c', 'examples/map_parallel.ml', '-o', "$work/map_parallel.cmx");
build('ocamlopt', '-O3', '-I', '+unix', 'unix.cmxa', "$work/map_parallel.cmx", '-o', "$work/ocaml");

sub measure {
    my ($name, $workers) = @_;
    local $ENV{PINE_WORKERS} = $workers;
    my @command = $name eq 'native' ? ("$work/native", '-s') :
        $workers ? ("$work/graph-runner", "$work/$name.pine", '-s') : ("$work/ocaml");
    my $pid = fork() // die $!;
    if (!$pid) {
        open STDOUT, '>', "$work/result" or die $!;
        open STDERR, '>', "$work/stats" or die $!;
        alarm 5;
        exec @command or die $!;
    }
    waitpid($pid, 0);
    my $exit = $?;
    my $stats = read_all("$work/stats");
    die "$name/$workers failed ($exit): $stats" if $exit;
    die "Incorrect result: $name/$workers\n" unless read_all("$work/result") eq "-224255\n";
    if ($ENV{PINE_PROFILE}) {
        my ($tasks) = $stats =~ /tasks=(\d+)/;
        my ($steps) = $stats =~ /(\d+) interactions/;
        printf "  %d handoffs, %d interactions\n", $tasks // 0, $steps;
    }
    $stats =~ /([\d.]+) s\b/ or die "Missing time: $stats";
    return 1000 * $1;
}

my @cases = (['graph', 1], ['graph', 8], ['hybrid', 1], ['hybrid', 8],
             ['native', 1], ['native', 8], ['ocaml', 0]);
my @times;
for my $round (0 .. 7) {
    for my $offset (0 .. $#cases) {
        my $index = ($round + $offset) % @cases;
        my $ms = measure(@{$cases[$index]});
        push @{$times[$index]}, $ms if $round;
    }
}
for my $index (0 .. $#cases) {
    my ($name, $workers) = @{$cases[$index]};
    my @sorted = sort { $a <=> $b } @{$times[$index]};
    printf "%s: %.3f ms median (%.3f..%.3f)\n", $workers ? "$name/$workers" : $name,
        $sorted[3], $sorted[0], $sorted[-1];
    local $ENV{PINE_PROFILE} = 1;
    measure($name, $workers) if $workers;
}