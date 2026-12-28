use strict;
use warnings;
use File::Temp qw(tempdir);

my $work = tempdir(CLEANUP => 1);
my $compiler = '_build/default/bin/main.exe';
my $bench = 'bench_map_sharing';
$ENV{SINE_WORKERS} = 8;
delete $ENV{SINE_PROFILE};

sub build {
    system(@_) == 0 or die "Failed: @_\n";
}

build('dune', 'build', 'bin/main.exe');
build('make', '-C', 'SINE', 'sine');
build('ocamlopt', '-O3', '-I', '+unix', '-c', "examples/$bench.ml", '-o', "$work/$bench.cmx");
build('ocamlopt', '-O3', '-I', '+unix', 'unix.cmxa', "$work/$bench.cmx", '-o', "$work/$bench");

sub measure {
    my ($want, @command) = @_;
    my $pid = fork() // die $!;
    if (!$pid) {
        open STDOUT, '>', "$work/result" or die $!;
        open STDERR, '>', "$work/stats" or die $!;
        alarm 8;
        exec @command or die $!;
    }
    waitpid($pid, 0);
    my $exit = $?;
    open my $log, '<', "$work/stats" or die $!;
    open my $out, '<', "$work/result" or die $!;
    local $/;
    my $stats = <$log>;
    die "Failed: @command (status $exit) $stats\n" if $exit;
    die "Incorrect output: @command\n" unless <$out> eq "$want\n";
    if ($ENV{SINE_PROFILE}) {
        my ($tasks) = $stats =~ /tasks=(\d+)/;
        my ($steps) = $stats =~ /(\d+) interactions/;
        print "  $tasks tasks, $steps interactions\n";
    }
    $stats =~ /([\d.]+) s\b/ or die "Missing time: $stats";
    return 1000 * $1;
}

for my $case (['map', 'mk_days', 500_000], ['sharing', 'again', 100_000]) {
    my ($name, $entry, $count) = @$case;
    my $want = $name eq 'map' ? $count % 7 + 1 : 510050;
    open my $input, '<', "examples/$name.opt" or die $!;
    my $source = do { local $/; <$input> };
    $source =~ s/\b$entry 10000\b/$entry $count/ or die "Missing $entry workload\n";
    open my $scaled, '>', "$work/$name.opt" or die $!;
    print {$scaled} $source;
    close $scaled or die $!;
    build($compiler, "$work/$name.opt", "$work/$name.sine");
    my @commands = (['./SINE/sine', "$work/$name.sine", '-s'], ["$work/$bench", $name, $count]);
    my @times = ([], []);
    for my $round (0 .. 7) {
        for my $index ($round % 2, 1 - $round % 2) {
            my $ms = measure($want, @{$commands[$index]});
            push @{$times[$index]}, $ms if $round;
        }
    }
    my ($optimal, $ocaml) = map { (sort { $a <=> $b } @$_)[3] } @times;
    printf "%s (%d), result %d: Optimal %.3f ms, OCaml %.3f ms, Optimal/OCaml %.3fx\n",
        $name, $count, $want, $optimal, $ocaml, $optimal / $ocaml;
    local $ENV{SINE_PROFILE} = 1;
    measure($want, @{$commands[0]});
}