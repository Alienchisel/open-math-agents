"""Check the five-pair application, preserved hypotheses, three curves and source tables."""
from pathlib import Path
import json
import csv
import re


def compact(s):
    return "".join(s.split())


def statement(src, theorem):
    match = re.search(r"^theorem " + re.escape(theorem) + r"(?=\s|:)", src, re.MULTILINE)
    assert match, theorem
    header = src[match.end():].split(":=", 1)[0]
    return compact(header)


def pairs(src, name):
    body = src.split("def " + name + " : List (ℕ × ℕ) :=", 1)[1].split("]", 1)[0]
    return [[int(a), int(b)] for a, b in re.findall(r"\((\d+),\s*(\d+)\)", body)]


def check(folder):
    source = (folder / "MO239499Five.lean").read_text(encoding="utf-8-sig")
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
    six=pairs(source,"six")
    assert len(six)==6 and [pair for pair in after if pair!=[7,31]]==six
    assert six==[[1,49],[1,259],[1,331],[1,337],[1,349],[1,379]]
    both="(h13:DescentBound13)(h731:Split217.Upper)"
    for old_name,new_name in (("seven_or_bound","six_or_bound"),("exceptional_seven","exceptional_six")):
        cond=statement(source,new_name)
        fin=statement(source,new_name+"_unconditional")
        assert cond.startswith(both) and cond.removeprefix(both)==fin
        assert statement(source,old_name+"_unconditional").replace("∈seven","∈six")==fin
        assert "463≤u*v∨(u,v)∈six∨(v,u)∈six" in fin
        assert "DescentBound" not in fin and "Split217.Upper" not in fin
    # Coefficient comparison for X = 7812s, Y = 1953n in the second curve.
    poly=[1]
    for slope in (36,28,124):
        poly=[a+slope*b for a,b in zip(poly+[0],[0]+poly)]
    poly[0]-=4
    assert [1953**2*c for c in poly]==[-11442627,91791*7812,559*7812**2,7812**3]
    assert "abbrevW:=E55991791(-11442627)" in linked
    assert "defUpper:Prop:=Finite(ClassesW)∧Nat.card(ClassesW)≤4" in linked
    end=source.split("namespace MO239499.Split217.Certified\n",1)[1]
    assert statement(end,"upper")==":Upper"
    assert statement(end,"five_dvd")=="(sn:ℤ)(he:4+n^2=(36*s+1)*(28*s+1)*(124*s+1)):(5:ℤ)∣4+n^2"
    raw=source.split("namespace MO239499.Split217.CubeTable\n",1)[1]
    raw=raw.split("def rows : List Row := [",1)[1].split("]",1)[0]
    with (folder/"candidates.csv").open(newline="",encoding="utf-8") as handle:
        rows=list(csv.reader(handle))[1:]
    assert len(rows)==65 and compact(raw)==",".join("⟨"+",".join(row)+"⟩" for row in rows)
    five = pairs(source, "large")
    assert five == [[1, 259], [1, 331], [1, 337], [1, 349], [1, 379]]
    assert six == [[1, 49]] + five
    assert min(u * v for u, v in five) == 259
    assert len({tuple(sorted(p)) for p in five}) == 5
    three = both + "(h49:At49.Three.Upper)"
    for old_name, new_name in (("six_or_bound", "five_or_bound"),
                               ("exceptional_six", "exceptional_five")):
        cond = statement(source, new_name)
        fin = statement(source, new_name + "_unconditional")
        assert cond.startswith(three) and cond.removeprefix(three) == fin
        assert statement(source, old_name + "_unconditional").replace("∈six", "∈large") == fin
        assert "463≤u*v∨(u,v)∈large∨(v,u)∈large" in fin
        assert all(s not in fin for s in ("Upper", "DescentBound", "UnitCover"))
    low = statement(source, "normalized_259_unconditional")
    assert low == statement(source, "five_or_bound_unconditional").split(":463≤", 1)[0] + ":259≤u*v"
    assert statement(source, "normalized_259") == three + low
    coeffs = [1]
    for slope in (36, 4, 196):
        coeffs = [a + slope*b for a, b in zip(coeffs + [0], [0] + coeffs)]
    coeffs[0] -= 4
    assert [441**2*c for c in coeffs] == [-583443, 26019*1764, 499*1764**2, 1764**3]
    assert 4 * 49 == 196
    assert "abbrevW:=E49926019(-583443)" in linked
    at49 = source.split("-- Eight49.lean\n", 1)[1].split("\n-- FivePairs.lean", 1)[0]
    assert "defUpper:Prop:=Finite(ClassesW)∧Nat.card(ClassesW)≤4" in compact(at49)
    assert statement(at49, "eight_classes") == (
        "{sn:ℤ}(he:Square49sn)(hu:¬(17:ℤ)∣196*s+1):∃f:Fin8→ClassesW,Function.Injectivef")
    count = source.split("namespace MO239499.At49.Count\n", 1)[1]
    assert statement(count, "upper") == ":Three.Upper"
    assert statement(count, "last_factor") == "{sn:ℤ}(he:Square49sn):(17:ℤ)∣196*s+1"
    return dict(earlier=before, previous=six, remaining=five, newlyRemoved=[[1, 49]],
                threshold=463, lowerBound=259, swappedOrder=True, normalizedHypothesesPreserved=True,
                exceptionalHypothesesPreserved=True, allClassBoundsSupplied=True,
                priorWitnessRows=len(rows), curveSubstitutions=3)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    here = Path(__file__).resolve().parent
    result = check(here)
    assert result == json.loads((here / "verification.json").read_bytes())["statementCheck"]
    print("Verified five pairs in both orders, the hypotheses, bounds 259 and 463, three curves and 65 prior rows.")
