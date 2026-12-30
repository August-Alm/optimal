use strict;
use warnings;
use Cwd qw(getcwd abs_path);
use File::Temp qw(tempdir);

my $root = getcwd();
my $work = tempdir(CLEANUP => 1);
my $revision = 'ac525baa51094e0f305280f052757b0fcfdb2216';
my $scott = '80da213e9573e2789627c4ac99c8d082fd9f29e5';
my $same = @ARGV && $ARGV[0] eq '--same-image';
shift if $same;
my $previous = @ARGV ? abs_path(shift) : undef;
die "Usage: perl examples/bench_engines.pl [--same-image] previous-pine\n" if $same && (!$previous || !-x $previous);
delete @ENV{grep { /^(PINE|SINE)_/ } keys %ENV};
$| = 1;

sub build {
    system(@_) == 0 or die "Failed: @_\n";
}

sub write_file {
    my ($file, $data) = @_;
    open my $out, '>:raw', $file or die "$file: $!";
    print {$out} $data or die $!;
    close $out or die $!;
}

sub read_file {
    open my $in, '<:raw', $_[0] or die "$_[0]: $!";
    local $/;
    return scalar <$in>;
}

sub sine_image {
    my @words = unpack 'Q*', shift;
    my $pos = 2;
    for (1 .. $words[1]) { $pos += 1 + int(($words[$pos] + 7) / 8) }
    my %tags = (11 => 8, 12 => 9, 13 => 8, 14 => 8);
    for (1 .. $words[0]) {
        my $end = $pos + 3 + 2 * ($words[$pos] + $words[$pos + 1]);
        die "Invalid graph length" if $end > @words;
        for ($pos += 2; $pos < $end; $pos++) {
            my $tag = $words[$pos] & 15;
            die "Cannot translate tagged data to SINE" if $tag == 15 || ($tag == 13 && ($words[$pos] & 0xfff0));
            $words[$pos] = 1 if $tag == 1;
            $words[$pos] += $tags{$tag} - $tag if exists $tags{$tag};
        }
    }
    die "Unexpected graph layout" unless $pos == @words;
    return pack 'Q*', @words;
}

unless ($same) {
    build('git', 'archive', "--output=$work/sine.tar", $revision, 'SINE', 'runtime');
    build('tar', '-xf', "$work/sine.tar", '-C', $work);
    build('make', '-C', "$work/SINE", 'sine');
    mkdir "$work/scott" or die $!;
    build('git', 'archive', "--output=$work/scott.tar", $scott, 'bin', 'lib', 'PINE', 'runtime', 'stdlib', 'dune-project', 'optimal.opam');
    build('tar', '-xf', "$work/scott.tar", '-C', "$work/scott");
    build('dune', 'build', '--root', "$work/scott", 'bin/main.exe', '@stdlib');
}
build('make', '-C', 'PINE', 'pine');
build('dune', 'build', 'bin/main.exe', '@stdlib');
my $libs = "$root/_build/default/stdlib/compiled";
my $control = "$work/scott/_build/default";
my $pine = "$root/PINE/pine";
my $sine = "$work/SINE/sine";
my @modes = (['SINE1', $sine, 1], ['Scott1', $pine, 1], ['PINE1', $pine, 1],
             ['SINE4', $sine, 4], ['auto4', $pine, 4],
             ['private4', $pine, 4, 0], ['shared4', $pine, 4, 1]);
push @modes, ['prev1', $previous, 1], ['prev4', $previous, 4], ['prevSh4', $previous, 4, 1] if $previous;
@modes = (['base1', $previous, 1], ['PINE1', $pine, 1], ['base4', $previous, 4], ['auto4', $pine, 4]) if $same;
chdir $work or die $!;
write_file('spin.opt', <<'OPT');
def spin (n: int) (v: int): int = if n <= 0 then v else spin (n - 1) ((v * 3 + 1) % 100003)
def main: int = spin 500000 42
OPT
write_file('tree.opt', <<'OPT');
import Stdlib
open Stdlib
module Items = Set(Int)
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) ((value * 3 + 1) % 100003)
def transform (value: int): int = iterate 5000 value
def plus (left: int) (right: int): int = left + right
def main: int = Items.fold_map transform plus 0 (Items.from_list (List.initialize 127 (fun index => index)))
OPT
my $spin = 42;
$spin = ($spin * 3 + 1) % 100003 for 1 .. 500000;
my $block = pack 'C*', 0 .. 255;
write_file('input.bin', $block x 256);
$block =~ s/([^A-Za-z0-9._~-])/sprintf('%%%02X', ord($1))/ge;
my $encoded = $block x 256;

sub measure {
    my ($mode, $name, $expected) = @_;
    my ($label, $engine, $workers, $shared) = @$mode;
    local $ENV{SINE_WORKERS} = $workers;
    local $ENV{PINE_WORKERS} = $workers;
    local $ENV{PINE_SHARED} = $shared if defined $shared;
    my $image = $engine eq $sine ? 'graph.sine' : $label =~ /^(Scott|prev)/ ? 'scott.pine' : 'graph.pine';
    unlink 'output.txt' or die $! if !defined($expected) && -e 'output.txt';
    my $pid = open my $out, '-|';
    die $! unless defined $pid;
    if (!$pid) {
        open STDERR, '>', 'stats' or die $!;
        alarm 5;
        exec $engine, $image, '-s' or die $!;
    }
    local $/;
    my $answer = <$out>;
    close $out or die "$name $label failed: " . read_file('stats');
    die "$name $label incorrect output" unless defined $expected
        ? $answer eq "$expected\n" : read_file('output.txt') eq $encoded;
    read_file('stats') =~ /(\d+) interactions, ([0-9.]+) s/ or die "Missing timing";
    return ($1, int($2 * 1000 + 0.5));
}

printf "%-16s", 'median ms';
printf '%10s', $_->[0] for @modes;
print "\n";
for my $case (['spin', $spin], ['map_parallel', -224255], ['fan_parallel', 40779, '--fold', 'off'],
              ['shared_list', -33178, '--fold', 'off'], ['scott', 499500],
              ['percent', undef, '-l', "$libs/string.olib", '-l', "$libs/io.olib"],
              ['tree', 6546826, '-l', "$libs/stdlib.olib"]) {
    my ($name, $expected, @flags) = @$case;
    my $source = -f "$name.opt" ? "$name.opt" : "$root/examples/$name.opt";
    build("$root/_build/default/bin/main.exe", @flags, $source, 'graph.pine');
    unless ($same) {
        s{^\Q$libs\E/}{$control/stdlib/compiled/} for @flags;
        build("$control/bin/main.exe", @flags, $source, 'scott.pine');
        write_file('graph.sine', sine_image(read_file('scott.pine')));
    }
    my (@times, $interactions);
    for my $pass (0 .. 4) {
        for my $offset (0 .. $#modes) {
            my $index = ($offset + $pass) % @modes;
            my ($count, $ms) = measure($modes[$index], $name, $expected);
            if ($modes[$index][2] == 1 && ($same || $modes[$index][0] ne 'PINE1')) {
                $interactions //= $count;
                die "$name differs in sequential work" if $interactions != $count;
            }
            push @{$times[$index]}, $ms;
        }
    }
    printf '%-16s', $name;
    printf '%10d', (sort { $a <=> $b } @$_)[2] for @times;
    print "\n";
}
chdir $root or die $!;