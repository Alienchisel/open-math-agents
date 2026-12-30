"""Recompute the seven blocks' roots and integer norms without Lean or the original search."""
import csv
import re
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def norm(a, b, c):
    # Multiplication by a + bw + cw² in the basis 1, w, w².
    x = (a, b, c)
    y = (472434*c, a + 11464*c, b)
    z = (472434*b, 11464*b + 472434*c, a + 11464*c)
    return sum(x[t] * (y[(t+1) % 3]*z[(t+2) % 3] - y[(t+2) % 3]*z[(t+1) % 3])
               for t in range(3))


def source_block(name):
    source = (here / "MO239499Five.lean").read_text(encoding="utf-8")
    label = "-- " + name + ".lean\nsection\n"
    require(source.count(label) == 1, "Missing source block " + name)
    return source.split(label, 1)[1].split("\nend\n\n-- ", 1)[0]


def main():
    with (here / "inputs.csv").open(encoding="ascii", newline="") as f:
        reader = csv.reader(f)
        require(next(reader) == ["p", "r", "aux", "a", "b", "c", "norm"], "Header")
        rows = [tuple(map(int, row)) for row in reader]
    src = source_block("FourBound49")
    bounds = [74, 600, 1300, 1900, 2350, 2750, 3170, 3500]
    segments = list(zip(bounds, bounds[1:]))
    require(len(re.findall(r"def rows\d+ : List Witness", src)) == 7, "Table count")
    for lo, end in reversed(segments):
        prefix = f"def rows{lo} : List Witness := ["
        require(src.count(prefix) == 1, "Missing or duplicate block")
        block = src.split(prefix, 1)[1].split("]", 1)[0]
        literals = [tuple(map(int, line.split(","))) for line in re.findall("⟨([^⟩]*)⟩", block)]
        require(literals == [row[:6] for row in rows if lo <= row[0] < end],
                f"Lean literals and CSV differ from {lo} to {end-1}")

    primes = [p for p in range(74, 3500) if all(p % d for d in range(2, isqrt(p)+1))]
    roots = {p: [r for r in range(p) if (r**3 - 11464*r - 472434) % p == 0] for p in primes}
    require([(p, r) for p in primes for r in roots[p]] == [row[:2] for row in rows],
            "Missing, extra, repeated or unordered keys")
    require((len(primes), sum(primes), len(rows)) == (468, 785050, 460), "Unexpected size")
    print(f"{len(primes)} primes and {sum(primes)} residues, {len(rows)} pairs")
    print("By number of roots", {m: sum(len(rs) == m for rs in roots.values()) for m in range(4)})
    for lo, end in reversed(segments):
        ps = [p for p in primes if lo <= p < end]
        print(f"[{lo}, {end-1}] {len(ps)} primes, {sum(ps)} residues, "
              f"{sum(len(roots[p]) for p in ps)} pairs")
    sizes = [1, 3, 3, 3, 2, 6]
    factors = [(), ((3, 2),), ((3, 1),), ((3, 0),), ((2, 0),), ((2, 0), (3, 2))]
    require({row[2] for row in rows} == set(range(6)), "Expected all six supplements")
    for p, r, i, a, b, c, n in rows:
        for q, t in ((p, r),) + factors[i]:
            require((a + b*t + c*t*t) % q == 0, f"Residue {t} mod {q}")
        det = norm(a, b, c)
        require(abs(det) == n == p*sizes[i], "Norm")
    print("All generator evaluations and absolute norm determinants passed.")
    print("Supplement counts", [sum(row[2] == i for row in rows) for i in range(6)])
    for p in primes:
        print(f"p = {p}, roots = {roots[p]}")


if __name__ == "__main__":
    main()
