use strict;
use warnings;
use Cwd qw(getcwd);
use File::Temp qw(tempdir);
use Time::HiRes qw(clock_gettime CLOCK_MONOTONIC);

my $root = getcwd();
my $work = tempdir(CLEANUP => 1);
my $compiler = '_build/default/bin/main.exe';

sub build {
    system(@_) == 0 or die "Failed: @_\n";
}

build('dune', 'build', 'bin/main.exe');
build('make', '-C', 'PINE', 'pine');
for my $lib (qw(string result option)) {
    build($compiler, "stdlib/$lib.opt", "$work/$lib.olib");
}
build($compiler, '-l', "$work/option.olib", 'stdlib/list.opt', "$work/list.olib");
build($compiler, '-l', "$work/result.olib", '-l', "$work/list.olib", 'stdlib/io.opt', "$work/io.olib");
my @source = ('-l', "$work/string.olib", '-l', "$work/io.olib", 'examples/percent.opt');
build($compiler, @source, "$work/percent.pine");
build($compiler, '--native', @source, "$work/native");
build('ocamlopt', '-O3', '-c', 'examples/percent.ml', '-o', "$work/percent.cmx");
build('ocamlopt', '-O3', "$work/percent.cmx", '-o', "$work/percent");

sub measure {
    my $start = clock_gettime(CLOCK_MONOTONIC);
    my $pid = fork() // die $!;
    if (!$pid) {
        alarm 5;
        exec {$_[0]} @_ or die $!;
    }
    waitpid($pid, 0);
    die "Failed: @_ (status $?)\n" if $?;
    return 1000 * (clock_gettime(CLOCK_MONOTONIC) - $start);
}

chdir $work or die $!;
my @commands = (["$root/PINE/pine", 'percent.pine'], ['./native'], ['./percent']);
my $block = pack('C*', 0 .. 255);
my $encoded = $block;
$encoded =~ s/([^A-Za-z0-9._~-])/sprintf('%%%02X', ord($1))/ge;

for my $kib (64, 256) {
    my $expected = $encoded x ($kib * 4);
    open my $input, '>:raw', 'input.bin' or die $!;
    print {$input} $block x ($kib * 4);
    close $input or die $!;
    my @times = map { [] } @commands;
    for my $round (0 .. 7) {
        for my $offset (0 .. $#commands) {
            my $index = ($round + $offset) % @commands;
            unlink 'output.txt' or die $! if -e 'output.txt';
            my $ms = measure(@{$commands[$index]});
            open my $output, '<:raw', 'output.txt' or die $!;
            local $/;
            die "Incorrect output: @{$commands[$index]}\n" unless <$output> eq $expected;
            push @{$times[$index]}, $ms if $round;
        }
    }
    my ($graph, $native, $ocaml) = map { (sort { $a <=> $b } @$_)[3] } @times;
    printf "%d KiB -> %d bytes: graph %.3f ms, native %.3f ms, OCaml %.3f ms, native/OCaml %.2fx\n",
        $kib, length($expected), $graph, $native, $ocaml, $native / $ocaml;
}
chdir $root or die $!;