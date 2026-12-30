use strict;
use warnings;
use Cwd qw(getcwd);
use File::Temp qw(tempdir);
use Time::HiRes qw(clock_gettime CLOCK_MONOTONIC);

my $root = getcwd();
my $work = tempdir(TMPDIR => 1, CLEANUP => 1);
my $compiler = "$root/_build/default/bin/main.exe";
delete $ENV{PINE_PROFILE};

sub build { system(@_) == 0 or die "Failed: @_\n" }
sub read_all {
    my ($file) = @_;
    open my $input, '<:raw', $file or die "$file: $!";
    local $/;
    return scalar <$input>;
}
sub write_all {
    my ($file, $contents) = @_;
    open my $output, '>:raw', $file or die "$file: $!";
    print {$output} $contents;
    close $output or die $!;
}

build('dune', 'build', 'bin/main.exe');
for my $lib (qw(string result option)) {
    build($compiler, "stdlib/$lib.opt", "$work/$lib.olib");
}
build($compiler, '-l', "$work/option.olib", 'stdlib/list.opt', "$work/list.olib");
build($compiler, '-l', "$work/result.olib", '-l', "$work/list.olib", 'stdlib/io.opt', "$work/io.olib");
my $original = read_all('examples/percent.opt');
my @cases;
sub variant {
    my ($name, $source, $cc) = @_;
    print "$name: ";
    write_all("$work/$name.opt", $source);
    build($cc // $compiler, '--native', "$work/$name.opt", "$work/$name");
    push @cases, $name;
}
sub replace_hex {
    my ($hex) = @_;
    my $source = $original;
    $source =~ s/def hex\b.*?(?=def unreserved\b)/$hex\n\n/s or die 'Missing hex';
    return $source;
}
sub replace_encode {
    my ($source, $encode) = @_;
    $source =~ s/def encode\b.*?(?=def range\b)/$encode\n\n/s or die 'Missing encode';
    return $source;
}

variant('original', $original);
variant('local', replace_hex(<<'OPT'));
def hex (digit: int): string =
  let d = if digit < 10 then 48 + digit else 55 + digit
  String.byte d
OPT
my $digit = <<'OPT';
def hex_digit (digit: int): int = if digit < 10 then 48 + digit else 55 + digit
OPT
my $helper = replace_hex($digit . 'def hex (digit: int): string = String.byte (hex_digit digit)');
variant('helper', $helper);
variant('repeat', replace_encode($helper, <<'OPT'));
def encode (byte: int): string =
  if unreserved byte then String.byte byte
  else
    let s = hex (byte / 16)
    "%" ++ s ++ s
OPT
my $split = replace_hex($digit . <<'OPT');
def high (byte: int): int = hex_digit (byte / 16)
def low (byte: int): int = hex_digit (byte % 16)
OPT
$split =~ s/hex \(byte \/ 16\) \+\+ hex \(byte % 16\)/String.byte (high byte) ++ String.byte (low byte)/ or die 'Missing digits';
variant('split', $split);
my $body = <<'OPT';
  if unreserved byte then String.byte byte
  else
    let hi = byte / 16
    let lo = byte % 16
    "%" ++ String.byte (if hi < 10 then 48 + hi else 55 + hi) ++ String.byte (if lo < 10 then 48 + lo else 55 + lo)
OPT
variant('inline_hex', replace_encode(replace_hex(''), "def encode (byte: int): string =\n$body"));
my $both = replace_encode(replace_hex(''), '');
$body =~ s/^/  /mg;
$both =~ s/then encode \(String.get text start\)/then\n    let byte = String.get text start\n$body/ or die 'Missing leaf';
variant('inline_both', $both);

# Private operators reuse PINE's BYTE and CAT, including allocation and reference counts.
build('cp', '-R', 'bin', 'lib', 'runtime', 'dune-project', $work);
mkdir "$work/PINE" or die $!;
build('cp', 'PINE/pine.c', glob('PINE/*.h'), "$work/PINE");
write_all("$work/runtime/operators.def", read_all('runtime/operators.def') . "\n" . <<'DEF');
CUSTOM(BENCH_HEX, 67, Int, Ignored, String, bench_hex)
CUSTOM(BENCH_ENCODE, 68, Int, String, String, bench_encode)
DEF
write_all("$work/runtime/operators.h", read_all('runtime/operators.h') . "\n" . <<'C');
static port op(u64, port, port);
static inline port bench_hex(port digit, port ignored) {
    i64 value = INT(digit);
    return op(BYTE, NUMP(value + (value < 10 ? 48 : 55)), NUMP(0));
}
static inline port bench_encode(port byte, port prefix) {
    i64 value = INT(byte);
    if ((value >= 48 && value <= 57) || (value >= 65 && value <= 90) ||
        (value >= 97 && value <= 122) || value == 45 || value == 46 || value == 95 || value == 126) {
        drop(prefix);
        return op(BYTE, byte, NUMP(0));
    }
    port high = bench_hex(NUMP(value / 16), NUMP(0));
    port low = bench_hex(NUMP(value % 16), NUMP(0));
    return op(CAT, op(CAT, prefix, high), low);
}
C
build('dune', 'build', '--root', $work, 'bin/main.exe');
my $private = "$work/_build/default/bin/main.exe";
variant('c_hex', replace_hex('external hex : int -> string = "BENCH_HEX"'), $private);
my $native = replace_encode(replace_hex(''), 'external encode : int -> string -> string = "BENCH_ENCODE"');
$native =~ s/encode \(String.get text start\)/encode (String.get text start) "%"/ or die 'Missing call';
variant('c_both', $native, $private);

chdir $work or die $!;
my $block = pack('C*', 0 .. 255);
write_all('input.bin', $block x 1024);
my $normal = $block;
$normal =~ s/([^A-Za-z0-9._~-])/sprintf('%%%02X', ord($1))/ge;
my $repeat = $normal;
$repeat =~ s/%([0-9A-F])[0-9A-F]/%$1$1/g;
my %expected = (normal => $normal x 1024, repeat => $repeat x 1024);
sub measure {
    my ($name) = @_;
    unlink 'output.txt' or die $! if -e 'output.txt';
    my $start = clock_gettime(CLOCK_MONOTONIC);
    my $pid = fork() // die $!;
    if (!$pid) {
        open STDERR, '>', 'stats' or die $!;
        alarm 5;
        exec "./$name", '-s' or die $!;
    }
    waitpid($pid, 0);
    my $ms = 1000 * (clock_gettime(CLOCK_MONOTONIC) - $start);
    die "$name failed: $?" if $?;
    die "Incorrect $name" unless read_all('output.txt') eq $expected{$name eq 'repeat' ? 'repeat' : 'normal'};
    my ($steps) = read_all('stats') =~ /(\d+) interactions/ or die 'No stats';
    return ($ms, $steps);
}
for my $workers (1, 8) {
    local $ENV{PINE_WORKERS} = $workers;
    my (%times, %steps);
    for my $round (0 .. 7) {
        for my $offset (0 .. $#cases) {
            my $name = $cases[($round + $offset) % @cases];
            my ($ms, $count) = measure($name);
            $steps{$name} = $count;
            push @{$times{$name}}, $ms if $round;
        }
    }
    for my $name (@cases) {
        my @sorted = sort { $a <=> $b } @{$times{$name}};
        printf "%d %-12s %8.3f ms (%7.3f..%7.3f), %d interactions\n",
            $workers, $name, $sorted[3], $sorted[0], $sorted[-1], $steps{$name};
    }
}
chdir $root or die $!;