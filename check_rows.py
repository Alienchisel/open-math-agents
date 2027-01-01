"""Independent checks of the prime intervals, cubic roots and norm witnesses.

Python 3.10+, standard library. The arithmetic here is independent of
Lean's certificate method. The Lean proof does not import this code.
"""
from collections import Counter
from math import isqrt
from pathlib import Path
import re

C, D = 596392, 177274290  # w^3 = C*w - D
LO, HI = 74, 118398
WEIGHT = (1, 3, 3, 3, 2, 6)
PLACE = (0, 2, 1, 0, 0, 2)


def check(ok, context):
    if not ok:
        raise ValueError(str(context))


def mul(left, right, p):
    a, b, c = left
    d, e, f = right
    g, h = b*f + c*e, c*f
    return ((a*d - D*g) % p, (a*e + b*d + C*g - D*h) % p,
            (a*f + b*e + c*d + C*h) % p)


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def root_count(p):
    # The gcd of the cubic with X^p - X has one factor per distinct root.
    power = (0, 1, 0)
    acc = (1, 0, 0)
    n = p
    while n:
        if n & 1:
            acc = mul(acc, power, p)
        power = mul(power, power, p)
        n //= 2
    left = [D % p, -C % p, 0, 1]
    right = trim([acc[0], (acc[1] - 1) % p, acc[2]])
    while right:
        inv = pow(right[-1], -1, p)
        while len(left) >= len(right):
            shift = len(left) - len(right)
            top = left[-1] * inv % p
            for j, v in enumerate(right):
                left[j+shift] = (left[j+shift] - top * v) % p
            trim(left)
        left, right = right, left
    return len(left) - 1


def norm(a, b, c):
    # Determinant of multiplication by a+bw+cw^2 in the basis 1,w,w^2.
    x, y, z = -D*c, -D*b, a+C*c
    t = C*b-D*c
    return a*(z*z - b*t) - x*(b*z - c*t) + y*(b*b - c*z)


def run(directory):
    prime = bytearray([1]) * (HI + 1)
    prime[0:2] = b"\0\0"
    for k in range(2, isqrt(HI)+1):
        if prime[k]:
            prime[k*k::k] = bytes((HI-k*k)//k+1)
    end = HI
    total = blocks = 0
    counts = Counter()
    for i in range(1, 12):
        s = (directory / f"MO239499Rows{i:02}.lean").read_text(encoding="utf8")
        parts = s.split("def data : Batch.Block where")[1:]
        check(len(parts) == 11, i)
        for part in parts:
            blocks += 1
            data = part.split("theorem checked", 1)[0]
            lo, hi = map(int, re.search(r"lo := (\d+)\s+hi := (\d+)", data).groups())
            check(LO <= lo <= hi == end, (lo, hi, end))
            end = lo-1
            entries = re.findall(r"^    \((\d+), \.(empty|split|single) ([^\n]+)", data, re.M)
            check([int(x[0]) for x in entries] ==
                  [p for p in range(lo, hi+1) if prime[p]], (lo, hi, "prime coverage"))
            roots = set()
            for word, kind, args in entries:
                p = int(word)
                take = {"empty": 0, "single": 1, "split": 3}[kind]
                values = set(map(int, re.findall(r"\d+", args)[:take]))
                check(root_count(p) == len(values), (p, "number of distinct roots"))
                counts[len(values)] += 1
                for r in values:
                    check(0 <= r < p and (r**3-C*r+D) % p == 0, (p, r, "root"))
                    roots.add((p, r))
            rows = re.findall(r"⟨([^⟩]+)⟩", data)
            check(len(rows) == len(roots), (lo, hi, "row count"))
            for row in rows:
                p, r, tag, a, b, c = map(int, row.split(","))
                check((p, r) in roots and 0 <= tag < 6, (p, r, tag))
                roots.remove((p, r))
                w, t = WEIGHT[tag], PLACE[tag]
                check((a+b*r+c*r*r) % p == 0, (p, r, "prime ideal"))
                check((a+b*t+c*t*t) % w == 0, (p, r, "supplement"))
                check(abs(norm(a, b, c)) == p*w, (p, r, "norm"))
                total += 1
            check(not roots, (lo, hi, "missing witnesses"))
    stats = {"intervals": blocks, "primes": sum(counts.values()), "witnesses": total,
             "primesByRootCount": {str(i): counts[i] for i in range(4)}}
    check(end == LO-1 and (blocks, sum(counts.values()), total) ==
          (121, 11143, 11194), stats)
    return stats


if __name__ == "__main__":
    print(run(Path(__file__).resolve().parent))
