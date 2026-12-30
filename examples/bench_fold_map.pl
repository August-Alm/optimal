use strict;
use warnings;
use File::Temp qw(tempdir);
use Time::HiRes qw(clock_gettime CLOCK_MONOTONIC);

my $work = tempdir(CLEANUP => 1);
system('dune', 'build', '@stdlib') == 0 or die "stdlib build failed\n";
system('make', '-C', 'PINE', 'pine') == 0 or die "PINE build failed\n";
my $count = 127;

sub measure {
    my ($image, $workers, $expected, $profile) = @_;
    local $ENV{PINE_WORKERS} = $workers;
    local $ENV{PINE_PROFILE};
    if ($profile) { $ENV{PINE_PROFILE} = 1 } else { delete $ENV{PINE_PROFILE} }
    my $start = clock_gettime(CLOCK_MONOTONIC);
    my $pid = open my $output, '-|' // die $!;
    die $! unless defined $pid;
    if (!$pid) {
        open STDERR, '>&', STDOUT or die $!;
        alarm 5;
        exec './PINE/pine', $image or die $!;
    }
    local $/;
    my $text = <$output>;
    close $output or die "Failed: $image ($workers workers): $text\n";
    my $ms = 1000 * (clock_gettime(CLOCK_MONOTONIC) - $start);
    die "Expected $expected, got $text\n" unless $text =~ /^\Q$expected\E$/m;
    return $ms unless $profile;
    return "tasks=$1 peak_helpers=$2 subtrees=$3 subtree_calls=$4 subtree_splits=$5"
        if $text =~ /tasks=(\d+).*peak_workers=(\d+) subtrees=(\d+) subtree_calls=(\d+) subtree_splits=(\d+)/;
    return "tasks=$1" if $text =~ /tasks=(\d+)/;
    die "Missing scheduler profile\n";
}

for my $kind (qw(Set Dict)) {
    my ($entry, $params, $initial) = $kind eq 'Set'
        ? ('index', '(key: int)', 'key')
        : ('(index, index + 1)', '(key: int) (value: int)', 'key + value');
    for my $iterations (0, 5000) {
        my $expected = 0;
        for my $key (0 .. $count - 1) {
            my $value = $kind eq 'Set' ? $key : 2 * $key + 1;
            $value = ($value * 3 + 1) % 100003 for 1 .. $iterations;
            $expected += $value;
        }
        my @cases;
        for my $fold (qw(foldr fold_map)) {
            my $reduce = $fold eq 'foldr' ? 'foldr step 0' : 'fold_map transform plus 0';
            my $args = $kind eq 'Set' ? 'key' : 'key value';
            open my $source, '>', "$work/fold.opt" or die $!;
            print {$source} <<"PROGRAM";
import Stdlib
open Stdlib
module Items = $kind(Int)
def iterate (remaining: int) (num: int): int =
  if remaining <= 0 then num else iterate (remaining - 1) ((num * 3 + 1) % 100003)
def transform $params: int = iterate $iterations ($initial)
def plus (left: int) (right: int): int = left + right
def step $params (acc: int): int = plus (transform $args) acc
def main: int =
  let entries = List.initialize $count (fun index => $entry)
  Items.$reduce (Items.from_list entries)
PROGRAM
            close $source or die $!;
            my $image = "$work/$fold.pine";
            system('_build/default/bin/main.exe', '-l', '_build/default/stdlib/compiled/stdlib.olib',
                "$work/fold.opt", $image) == 0 or die "Failed to compile $kind.$fold\n";
            push @cases, { fold => $fold, image => $image, workers => $_, times => [] } for (1, 4, 8);
        }
        for my $round (0 .. 5) {
            for my $offset (0 .. $#cases) {
                my $case = $cases[($round + $offset) % @cases];
                my $ms = measure($case->{image}, $case->{workers}, $expected, 0);
                push @{$case->{times}}, $ms if $round;
            }
        }
        for my $case (@cases) {
            my $median = (sort { $a <=> $b } @{$case->{times}})[2];
            my $tasks = $case->{workers} == 1 ? 'tasks=-' : measure($case->{image}, $case->{workers}, $expected, 1);
            printf "%s.%s keys=%d iterations=%d workers=%d median=%.2f ms %s sum=%d\n",
                $kind, $case->{fold}, $count, $iterations, $case->{workers}, $median, $tasks, $expected;
        }
    }
}