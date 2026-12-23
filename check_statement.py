"""Check both applications, the seven-pair list and the point change of variables."""
from pathlib import Path
import json
import re


def compact(s):
    return "".join(s.split())


def statement(src, theorem):
    header = src.split("theorem " + theorem, 1)[1].split(":=", 1)[0]
    return compact(header)


def pairs(src, name):
    body = src.split("def " + name + " : List (ℕ × ℕ) :=", 1)[1].split("]", 1)[0]
    return [[int(a), int(b)] for a, b in re.findall(r"\((\d+),\s*(\d+)\)", body)]


def check(folder):
    source = (folder / "MO239499Seven.lean").read_text(encoding="utf-8-sig")
    imports = re.findall(r"^import (\S+)", source, re.MULTILINE)
    assert imports and all(i.startswith("Mathlib.") for i in imports)
    assert "defresidual:List(ℕ×ℕ):=small++large" in compact(source)
    before = pairs(source, "small") + pairs(source, "large")
    after = pairs(source, "seven")
    assert len(before) == 8 and len(after) == 7
    assert before == [[1, 13]] + after
    assert len({tuple(sorted(p)) for p in before}) == 8
    assert all(0 < u < v and u*v < 463 for u, v in before)

    bound = "(bound:DescentBound13)"
    for name in ("seven_or_bound", "exceptional_seven"):
        original = statement(source, name)
        current = statement(source, name + "_unconditional")
        assert original.startswith(bound)
        assert original.removeprefix(bound) == current
        assert "463≤u*v∨(u,v)∈seven∨(v,u)∈seven" in current
        assert "DescentBound" not in current and "UnitCover" not in current
    public = statement(source, "eight_or_bound")
    actual = statement(source, "seven_or_bound_unconditional")
    assert public.count("residual") == 2 and public.replace("residual", "seven") == actual
    assert statement(source, "descent_bound") == ":DescentBound13"
    assert statement(source, "five_of_square") == "{sn:ℤ}(he:Square13sn):5∣4+n^2"
    assert "defN(suv:ℕ):ℕ:=(36*s+1)*(4*s*u+1)*(4*s*v+1)" in compact(source)
    linked = compact(source)
    assert "defDescentBound(p:ℕ):Prop:=Finite(Classes(modelp))∧Nat.card(Classes(modelp))≤2" in linked
    assert "defSquare(p:ℕ)(sn:ℤ):Prop:=4+n^2=(36*s+1)*(4*s+1)*(4*s*p+1)" in linked
    # Substitution X = 468s, Y = 117n into the curve, in ascending powers of s.
    prod = [1]
    for slope in (36, 4, 52):
        prod = [a + slope*b for a, b in zip(prod + [0], [0] + prod)]
    prod[0] -= 4
    assert [117**2 * c for c in prod] == [-41067, 2691*468, 139*468**2, 468**3]
    assert 78**2 == (-39)**3 + 139*(-39)**2 + 2691*(-39) - 41067
    assert "abbrevW:=E1392691(-41067)" in linked
    return dict(previous=before, remaining=after, removed=[[1, 13]], threshold=463,
                swappedOrder=True, normalizedHypothesesPreserved=True,
                exceptionalHypothesesPreserved=True, classBoundPremiseRemoved=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    here = Path(__file__).resolve().parent
    result = check(here)
    assert result == json.loads((here / "verification.json").read_bytes())["statementCheck"]
    print("Verified headers, order reversal, threshold, the 8-to-7 list change and the curve substitution.")
