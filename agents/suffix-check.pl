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
# A domain root that forwards a family from a lower file of its domain (`oper addInt = basic.addInt`,
# the alias keeping the lower file's spelling) is not judged on those lines and claims no name by
# them: only the names a file declares itself, and its bare-named aliases, claim bare names.
# The extended nonnegative reals (`std/real/extended-nonnegative`) are a family of their own, not
# part of Real: `real.mul` and `extended_nonnegative.mul` in one file collide, so Real takes
# `mulReal`. Their own names are not judged, and they claim target names against the other families
# only in a file that spells them with the `ExtendedNonnegativeReal` suffix.
# A theory under `std/theories/<topic>/` is judged in the domain it belongs to (`galois` is field
# theory), so its names follow that domain's root.
# The counting theory (`std/peano/sized.b4m`) states sizes of an abstract sort: its names are not
# Nat's and are not judged.
#
#   --as PATH    FILE holds the content of PATH (a staged blob); PATH decides the file's domain.
#   --lines SPEC report only these lines of the file, e.g. 12,40-52 (the lines a commit adds).
#   no FILE      every std/**/*.b4m.
#
# Exit status 1 if anything is reported.
use strict; use warnings;

my %SORT = (peano => 'Nat', integer => 'Int', rational => 'Rat', real => 'Real', complex => 'Complex');
our $DOMAIN = q();
# the domain a `std/theories/<topic>/` directory is a theory of; a topic of its own stays `theories`
our %THEORY_DOMAIN = (galois => q(field));
sub subsort_root {
    my ($root, $path) = @_;
    # the counting theory states sizes of an abstract sort: its names are not Nat's
    return q(sized) if $root eq q(peano) && $path =~ m{^std/peano/sized};
    return $root unless $DOMAIN ne q(real) && $root eq q(real) && $path =~ m{^std/real/extended-nonnegative};
    return q(extended_nonnegative);
}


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

# whether a family claims the bare names of its targets against the other families: every sort does,
# except the extended nonnegative reals in a file that spells them by hand (`_EXTENDED`, `Extended`)
sub claims {
    my ($root, $aliases) = @_;
    return 1 unless $root eq q(extended_nonnegative);
    return scalar grep { suffixed($_->{name}, q(ExtendedNonnegativeReal)) } @$aliases;
}

my %root_cache;
sub root_names {
    my ($domain) = @_;
    return %{ $root_cache{$domain} } if $root_cache{$domain};
    my %n = declared_names("std/$domain.b4m");
    $root_cache{$domain} = \%n;
    return %n;
}

# Which sort root a name of a sub-theory comes from: follow one alias at a time through the
# theory's own header until it reaches a sort root (peano, integer, ...).
my %alias_cache;
sub header_aliases {
    my ($path) = @_;
    return $alias_cache{$path} if $alias_cache{$path};
    my (%ns, %nspath, %alias);
    if (open my $fh, '<', $path) {
        while (<$fh>) {
            if (/^theory\s+(\w+)\s+<<<\s+"(std\/([\w-]+)[^"]*)"/) { $ns{$1} = $3; $nspath{$1} = $2; next }
            last if /^(theorem|lemma|exercise)\b/;
            $alias{$2} = { ns => $3, target => $4 } if /^(const|oper|pred|macro)\s+(\w+)\s*=\s*(\w+)\.(\w+)/;
        }
    }
    return $alias_cache{$path} = { ns => \%ns, nspath => \%nspath, alias => \%alias };
}
sub resolve_sort {
    my ($path, $name, $depth) = @_;
    return if $depth > 4;
    my $h = header_aliases($path);
    my $a = $h->{alias}{$name} or return;
    my $root = $h->{ns}{ $a->{ns} } or return;
    return (subsort_root($root, $h->{nspath}{ $a->{ns} }), $a->{target}) if $SORT{$root};
    return resolve_sort($h->{nspath}{ $a->{ns} }, $a->{target}, $depth + 1);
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
    my (%ns, %nspath, @alias, %own);
    my $n = 0;
    while (my $line = <$fh>) {
        $n++;
        if ($line =~ /^theory\s+(\w+)\s+<<<\s+"(std\/([\w-]+)[^"]*)"/) { $ns{$1} = $3; $nspath{$1} = $2; next }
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
    # a theory under std/theories is judged in the domain it is a theory of
    if ($domain eq q(theories) && $logical =~ m{^std/theories/([\w-]+)}) {
        $domain = $THEORY_DOMAIN{$1} // $domain;
    }
    $DOMAIN = $domain;
    # the domain root is judged on what it declares: its own aliases are the names under judgement
    my %base = $logical eq "std/$domain.b4m" ? %own : (%own, root_names($domain));

    my %family;                                  # root theory => [aliases]
    for my $a (@alias) {
        next unless exists $ns{$a->{ns}};
        # the residue-class theories carry their own `Zn` suffix by hand
        next if $nspath{$a->{ns}} =~ m{^std/integer/mod-n};
        (my $root = $ns{$a->{ns}}) =~ s{/.*}{};
        if ($SORT{$root} && $root ne $domain) { $a->{sort_root} = subsort_root($root, $nspath{$a->{ns}}) }
        elsif ($root eq $domain) {
            # an alias of a sub-theory of this domain: follow it to the sort it comes from
            my ($r, $t) = resolve_sort($nspath{$a->{ns}}, $a->{target}, 0);
            if ($r && $r ne $domain) { $a->{sort_root} = $r; $a->{forward} = ($a->{name} eq $a->{target} && $a->{name} ne $t); $a->{target} = $t }
        }
        next unless $a->{sort_root};
        # a root forwarding a family from a lower file keeps the lower file's spelling: it claims no name
        next if $a->{forward} && $logical eq "std/$domain.b4m";
        push @{ $family{ $a->{sort_root} } }, $a;
    }
    for my $root (sort keys %family) {
        # the extended nonnegative reals are a family of their own, not lumped into Real: they claim
        # the bare names of their targets against the other families, and are not judged here
        my $sfx = $SORT{$root} // q();
        my $judged = $root ne q(extended_nonnegative) && $root ne q(sized);
        my @names = @{ $family{$root} };
        # the constants `pi`, `e` and `i` are the style guide's exceptions and keep their names
        @names = grep { !($_->{kind} eq 'const' && $_->{name} =~ /^(?:pi|e|i)$/) } @names;
        my %in_family = map { $_ => 1 } @names;
        # a bare alias of ANOTHER theory in this file also claims its name
        # another sort family claims the names it would take bare (its targets), not the names it
        # happens to carry now, so the verdict does not change once a family is suffixed
        my %other_root = map { my $r = $_; map { ($_ => $r) } @{ $family{$r} } } grep { $_ ne $root && claims($_, $family{$_}) } keys %family;
        my %owned = (%base, map { ($other_root{$_} ? $_->{target} : $_->{name}) => 1 } grep { !$in_family{$_} } @alias);
        my ($collides) = grep { $owned{ $_->{target} } } @names;
        if (!$judged) { }
        elsif ($collides) {
            for my $a (grep { !suffixed($_->{name}, $sfx) && (!%only || $only{$_->{line}}) } @names) {
                printf "%s:%d\tMUST-SUFFIX\t%s %s = %s.%s\t%s family collides on '%s'\t%s\t%s\n",
                    $logical, $a->{line}, $a->{kind}, $a->{name}, $a->{ns}, $a->{target}, $sfx, $collides->{target},
                    $sfx, $a->{target};
                $must_suffix++;
            }
        } else {
            for my $a (grep { suffixed($_->{name}, $sfx) && $_->{name} ne $_->{target} && (!%only || $only{$_->{line}}) } @names) {
                printf "%s:%d\tMUST-BE-BARE\t%s %s = %s.%s\tno %s name collides here\t%s\t%s\n",
                    $logical, $a->{line}, $a->{kind}, $a->{name}, $a->{ns}, $a->{target}, $sfx,
                    $sfx, $a->{target};
                $must_bare++;
            }
        }
    }
}
print STDERR "$must_suffix bare names in a family that must be suffixed; $must_bare suffixed names in a family nothing competes for\n";
exit(($must_suffix + $must_bare) ? 1 : 0);
