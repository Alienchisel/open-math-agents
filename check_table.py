"""Cross-check all eleven prime intervals for 7 through 3923, independent of Lean."""
import csv
import json
import re
from math import isqrt
from pathlib import Path

from check_inputs import norm, require, source_block

here = Path(__file__).resolve().parent


def prime_flags(n):
    flags = [False, False] + [True] * (n - 1)
    for d in range(2, isqrt(n) + 1):
        if flags[d]:
            for multiple in range(d*d, n + 1, d):
                flags[multiple] = False
    return flags


def prime_roots(p):
    # Finite differences of X^3 - 11464 X - 472434, starting at X = 0.
    value, delta, second = -472434, -11463, 6
    for x in range(p):
        if value % p == 0:
            yield p, x
        value, delta, second = value + delta, delta + second, second + 6


def read_rows(file, ident):
    src = source_block(file)
    begin = "def " + ident + " : List Witness := ["
    require(src.count(begin) == 1, f"Table declaration {file}.{ident}")
    block = src.split(begin, 1)[1].split("]", 1)[0]
    return [tuple(map(int, line.split(","))) for line in re.findall("⟨([^⟩]*)⟩", block)]


def main():
    bounds = [74, 600, 1300, 1900, 2350, 2750, 3170, 3500]
    parts = [(7, 73, "Through73At49", "rows")]
    parts += [(lo, end - 1, "FourBound49", f"rows{lo}")
              for lo, end in zip(bounds, bounds[1:])]
    parts += [(3500, 3799, "Upper3500At49", "rows"),
              (3800, 3916, "Upper3800At49", "rows"),
              (3917, 3923, "Endpoint49", "rows")]
    flags = prime_flags(3923)
    expected, first = [], 7
    all_rows, summaries = [], []
    for lo, hi, file, key in parts:
        require(lo == first and lo <= hi, "Interval boundary")
        first = hi + 1
        primes = [p for p in range(lo, hi + 1) if flags[p]]
        pairs = [key_pair for p in primes for key_pair in prime_roots(p)]
        rows = read_rows(file, key)
        require([z[:2] for z in rows] == pairs, f"Prime and root mismatch in {file}.{key}")
        expected.extend(pairs)
        all_rows.extend(rows)
        summaries.append(dict(lo=lo, hi=hi, file=file + ".lean", table=key, primes=len(primes),
                              residues=sum(primes), pairs=len(pairs)))
    require(first == 3924 and len(expected) == len(set(expected)) == 533, "Global count")
    with (here / "full_table.csv").open(encoding="ascii", newline="") as f:
        source = csv.reader(f)
        require(next(source) == ["p", "r", "aux", "a", "b", "c", "norm"], "Header")
        table = [tuple(map(int, row)) for row in source]
    require(all_rows == [z[:6] for z in table], "Full source table differs from Lean literals")
    with (here / "inputs.csv").open(encoding="ascii", newline="") as f:
        subset = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    require(subset == [z for z in table if 74 <= z[0] < 3500], "Subset differs")
    for p, r, i, a, b, c, n in table:
        weight, t = [(1, 0), (3, 2), (3, 1), (3, 0), (2, 0), (6, 2)][i]
        require(0 <= i < 6 and (a + r*(b + r*c)) % p == 0, "Main residue")
        require((a + t*(b + t*c)) % weight == 0, "Supplementary residue")
        require(abs(norm(a, b, c)) == n == p*weight, "Absolute norm")
    totals = {k: sum(v[k] for v in summaries) for k in ("primes", "residues", "pairs")}
    print(json.dumps(dict(intervals=summaries, totals=totals), indent=2))


if __name__ == "__main__":
    main()
