#!/usr/bin/perl
# suffix-check.pl [--as PATH] [--lines SPEC] [FILE...]
#
# Deterministic check of the bare-names rule (agents/style-guide.md, "Bare names" and "The subscript
# rule"). The pre-commit review does not judge this rule; this script does.
#
# For each std file F, each VISITING sort S (a sort whose theory is not F's own domain) has a
# family of aliases in F (`oper add = peano.add`). The rule:
#   * the family takes the suffix as a whole if even ONE of its names collides with a name F or
#     F's domain root declares, or with the bare name of another alias in F;
#   * otherwise every name of the family stays bare.
# The script reports both directions: a bare name in a family that must be suffixed, and a
# suffixed name in a family nothing competes for. Aliases are the only names it can attribute to
# a sort, so a name F declares itself is out of scope.
#
#   --as PATH    FILE holds the content of PATH (a staged blob); PATH decides the file's domain.
#   --lines SPEC report only these lines of the file, e.g. 12,40-52 (the lines a commit adds).
#   no FILE      every std/**/*.b4m.
#
# Exit status 1 if anything is reported.
use strict; use warnings;

my %SORT = (peano => 'Nat', integer => 'Int', rational => 'Rat', real => 'Real', complex => 'Complex');

sub suffixed {
    my ($name, $sfx) = @_;
    my $up = uc $sfx;
    return $name =~ /(?:[a-z0-9]\Q$sfx\E(?:[A-Z]|$))|(?:_\Q$up\E(?:_|$))/ ? 1 : 0;
}

# names a file declares (any kind that takes a bare name), alias or not
sub declared_names {
    my ($path) = @_;
    my %n;
    open my $fh, '<', $path or return %n;
    while (<$fh>) {
        last if /^(theorem|lemma|exercise)\b/;
        $n{$2} = 1 if /^(const|oper|pred|macro|sort)\s+(\w+)/;
    }
    return %n;
}

my %root_cache;
sub root_names {
    my ($domain) = @_;
    return %{ $root_cache{$domain} } if $root_cache{$domain};
    my %n = declared_names("std/$domain.b4m");
    $root_cache{$domain} = \%n;
    return %n;
}

my ($as, %only);
while (@ARGV && $ARGV[0] =~ /^--/) {
    my $opt = shift @ARGV;
    if ($opt eq '--as') { $as = shift @ARGV }
    elsif ($opt eq '--lines') {
        for my $part (split /,/, shift @ARGV) {
            my ($lo, $hi) = $part =~ /^(\d+)(?:-(\d+))?$/ or next;
            $only{$_} = 1 for $lo .. ($hi // $lo);
        }
    } else { die "unknown option $opt\n" }
}
my @files = @ARGV ? @ARGV : split /\n/, `find std -name '*.b4m' | sort`;

my ($must_suffix, $must_bare) = (0, 0);
for my $file (@files) {
    open my $fh, '<', $file or next;
    my (%ns, @alias, %own);
    my $n = 0;
    while (my $line = <$fh>) {
        $n++;
        if ($line =~ /^theory\s+(\w+)\s+<<<\s+"std\/([\w-]+)/) { $ns{$1} = $2; next }
        last if $line =~ /^(theorem|lemma|exercise)\b/;
        if ($line =~ /^(const|oper|pred|macro)\s+(\w+)\s*=\s*(\w+)\.(\w+)/) {
            push @alias, { kind => $1, name => $2, ns => $3, target => $4, line => $n };
        } elsif ($line =~ /^(const|oper|pred|macro|sort)\s+(\w+)/) {
            $own{$2} = 1;                        # declared here, not an alias
        }
    }
    close $fh;
    my $logical = defined $as ? $as : $file;
    (my $domain = $logical) =~ s{^std/([\w-]+)(?:/.*|\.b4m)$}{$1};
    my %base = (%own, root_names($domain));

    my %family;                                  # root theory => [aliases]
    for my $a (@alias) {
        next unless exists $ns{$a->{ns}};
        (my $root = $ns{$a->{ns}}) =~ s{/.*}{};
        next if $root eq $domain || !$SORT{$root};
        push @{ $family{$root} }, $a;
    }
    for my $root (sort keys %family) {
        my $sfx = $SORT{$root};
        my @names = @{ $family{$root} };
        my %in_family = map { $_ => 1 } @names;
        # a bare alias of ANOTHER theory in this file also claims its name
        my %owned = (%base, map { ($_->{name} => 1) } grep { !$in_family{$_} } @alias);
        my ($collides) = grep { $owned{ $_->{target} } } @names;
        if ($collides) {
            for my $a (grep { !suffixed($_->{name}, $sfx) && (!%only || $only{$_->{line}}) } @names) {
                printf "%s:%d\tMUST-SUFFIX\t%s %s = %s.%s\t%s family collides on '%s'\n",
                    $logical, $a->{line}, $a->{kind}, $a->{name}, $a->{ns}, $a->{target}, $sfx, $collides->{target};
                $must_suffix++;
            }
        } else {
            for my $a (grep { suffixed($_->{name}, $sfx) && (!%only || $only{$_->{line}}) } @names) {
                printf "%s:%d\tMUST-BE-BARE\t%s %s = %s.%s\tno %s name collides here\n",
                    $logical, $a->{line}, $a->{kind}, $a->{name}, $a->{ns}, $a->{target}, $sfx;
                $must_bare++;
            }
        }
    }
}
print STDERR "$must_suffix bare names in a family that must be suffixed; $must_bare suffixed names in a family nothing competes for\n";
exit(($must_suffix + $must_bare) ? 1 : 0);
