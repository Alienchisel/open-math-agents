import MO239499Four

/-! Check the actual quotient, the point at infinity and separation of the two classes. -/

namespace MO239499.At337.BoundAudit
open MO239499.Nodal WeierstrassCurve WeierstrassCurve.Affine

example : DescentBound 337 := Count.descentBound

example : Finite ((model 337).Point ⧸ (twice (model 337)).range) ∧
    Nat.card ((model 337).Point ⧸ (twice (model 337)).range) = 2 :=
  ⟨Count.descentBound.1, Count.card_eq_two⟩

example : cl (0 : (model 337).Point) = Count.representative false := map_zero cl

example : Count.representative true = cl P := rfl

example : Count.representative false ≠ Count.representative true :=
  Ne.symm MO239499.At337.known

example (R : (model 337).Point) :
    (∃ Q : (model 337).Point, Q + Q = R) ∨
    (∃ Q : (model 337).Point, Q + Q = R - P) := by
  rcases Count.point_cases R with h | h
  · exact Or.inl ((class_zero _).mp h)
  · right
    apply (class_zero _).mp
    rw [map_sub, h, sub_self]

example {S : Prop} (consume : DescentBound 337 → S) : S :=
  consume Count.descentBound

end MO239499.At337.BoundAudit

/-! Verify the normalized statement with the product and candidates expanded. -/
namespace MO239499.Retro.After337.Audit

example {s u v z n : ℕ} (hs : s.Prime) (hmin : 17 < s)
    (hu : u%6 = 1) (hv : v%6 = 1) (hne : u ≠ v)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (hz : z*u*v = (36*s+1)*(u+v)+9)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) :
    463 ≤ u*v ∨
    (u,v) ∈ [(1,259),(1,331),(1,349),(1,379)] ∨
    (v,u) ∈ [(1,259),(1,331),(1,349),(1,379)] := by
  have h := four_or_bound_unconditional hs hmin hu hv hne hp hq hr hz he
  rw [four_count.1] at h
  exact h

/-- Exclusion in both orders needs no cofactor equation or lower bound on uv. -/
example {s u v n : ℕ} (hmin : 17 < s)
    (hu : u%6 = 1) (hv : v%6 = 1)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) :
    (u,v) ≠ (1,337) ∧ (u,v) ≠ (337,1) := by
  have ne := avoid337 hmin hu hv hp hq hr he
  constructor
  · intro h
    exact ne (congrArg (fun p : ℕ × ℕ => p.1*p.2) h)
  · intro h
    exact ne (congrArg (fun p : ℕ × ℕ => p.1*p.2) h)

/-- The old list loses exactly the indicated entry and keeps 331. -/
example : large = [(1,259),(1,331),(1,337),(1,349),(1,379)] ∧
    large.erase (1,337) = four ∧ (1,331) ∈ four ∧
    four.length = 4 ∧ four.Nodup ∧
    (1,337) ∉ four ∧ (337,1) ∉ four := by decide +kernel

end MO239499.Retro.After337.Audit

/-! Check the original interface and the explicit candidates in both orders. -/
namespace MO239499.Retro.After337.Audit

open MO239499.Normalized MO239499.Exceptional

example {s p q r n : ℕ} (x : Case p q r n) (hm : multiplier p n = 3)
    (hp : p = 36*s+1) (hs : s.Prime) (hne : q ≠ r) :
    ∃ u v z : ℕ, Triple s p q r u v z ∧
      (463 ≤ u*v ∨ (u,v) ∈ [(1,259),(1,331),(1,349),(1,379)] ∨
        (v,u) ∈ [(1,259),(1,331),(1,349),(1,379)]) := by
  have h := exceptional_four_unconditional x hm hp hs hne
  rw [four_count.1] at h
  exact h

/-- For the given witnesses, product below 463 forces the explicit list. -/
example {s p q r n u v z : ℕ} (x : Case p q r n)
    (hm : multiplier p n = 3) (hs : s.Prime) (hne : q ≠ r)
    (t : Triple s p q r u v z) (h : u*v < 463) :
    (u,v) ∈ [(1,259),(1,331),(1,349),(1,379)] ∨
    (v,u) ∈ [(1,259),(1,331),(1,349),(1,379)] := by
  have a := (four_of_triple x hm hs hne t).resolve_left (Nat.not_le.mpr h)
  rw [four_count.1] at a
  exact a

example {s p q r n u v z : ℕ} (x : Case p q r n)
    (hm : multiplier p n = 3) (hs : s.Prime) (hne : q ≠ r)
    (t : Triple s p q r u v z) : u*v ≠ 337 := by
  have no : ∀ a ∈ four, a.1*a.2 ≠ 337 := by decide +kernel
  rcases four_of_triple x hm hs hne t with hi | h | h
  · omega
  · exact no (u,v) h
  · rw [Nat.mul_comm]
    exact no (v,u) h

end MO239499.Retro.After337.Audit

/-! The integer obstruction uses no primality or cofactor hypothesis. -/
namespace MO239499.At337.BoundAudit

example {s n : ℤ} (he : 4+n^2 = (36*s+1)*(4*s+1)*(1348*s+1)) :
    (5 : ℤ) ∣ 4+n^2 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (4+n^2) 5).mp ?_
  push_cast
  by_contra h
  apply exclude337 Count.descentBound (s := s) (n := n) h
  unfold MO239499.Nodal.Square
  rw [show (4:ℤ)*s*↑(337:ℕ) = 1348*s by norm_num; ring]
  exact he

end MO239499.At337.BoundAudit

#print axioms MO239499.Retro.After337.four_of_triple
#print axioms MO239499.Retro.After337.exceptional_four_unconditional
#print axioms MO239499.Retro.After337.four
#print axioms MO239499.Retro.After337.four_count
#print axioms MO239499.Retro.After337.avoid337
#print axioms MO239499.Retro.After337.four_or_bound_unconditional
#print axioms MO239499.Retro.five_or_bound_unconditional
#print axioms MO239499.Retro.exceptional_five_unconditional
#print axioms MO239499.Retro.exceptional_five
#print axioms MO239499.Retro.five_count
#print axioms MO239499.At337.Count.descentBound
#print axioms MO239499.At337.Count.card_eq_two
#print axioms MO239499.Exceptional.Case
#print axioms MO239499.Exceptional.multiplier
#print axioms MO239499.Exceptional.Fixed.improved_min
#print axioms MO239499.Normalized.Triple
#print axioms MO239499.Normalized.normalize
#print axioms MO239499.At337.prime_branch
#print axioms MO239499.At337.unit5
#print axioms MO239499.At337.exclude337
#print axioms MO239499.At337.extend343
#print axioms MO239499.Retro.large
#print axioms MO239499.CurvePairs.N
#print axioms MO239499.Nodal.DescentBound
#print axioms MO239499.At337.Count.affine_cases
#print axioms MO239499.At337.Count.point_cases
#print axioms MO239499.At337.Count.class_cases
#print axioms MO239499.At337.Count.representative
#print axioms MO239499.At337.Count.bijective
#print axioms MO239499.At337.TwoAffine.point_cases
#print axioms MO239499.At337.Halve.halve_of_trivial
#print axioms MO239499.At337.Chord.cl_eq
#print axioms MO239499.At337.P
#print axioms MO239499.At337.known
#print axioms MO239499.At337.TwoAffine.at_most_two
#print axioms MO239499.Nodal.model
#print axioms MO239499.Nodal.cl
#print axioms MO239499.Nodal.class_zero
#print axioms MO239499.Nodal.twice
#print axioms MO239499.Nodal.Classes
#print axioms MO239499.Retro.normalized_259_unconditional
#print axioms MO239499.At337.ClassCover.class_cover
#print axioms MO239499.At337.ClassCover.product_bound
#print axioms MO239499.At337.ClassCover.label_bound
#print axioms MO239499.At337.four337
#print axioms MO239499.At337.Block118299.checked
#print axioms MO239499.At337.Block118099.checked
#print axioms MO239499.At337.Block117099.checked
#print axioms MO239499.At337.Block116099.checked
#print axioms MO239499.At337.Block115099.checked
#print axioms MO239499.At337.Block114099.checked
#print axioms MO239499.At337.Block113099.checked
#print axioms MO239499.At337.Block112099.checked
#print axioms MO239499.At337.Block111099.checked
#print axioms MO239499.At337.Block110099.checked
#print axioms MO239499.At337.Block109099.checked
#print axioms MO239499.At337.Block108099.checked
#print axioms MO239499.At337.Block107099.checked
#print axioms MO239499.At337.Block106099.checked
#print axioms MO239499.At337.Block105099.checked
#print axioms MO239499.At337.Block104099.checked
#print axioms MO239499.At337.Block103099.checked
#print axioms MO239499.At337.Block102099.checked
#print axioms MO239499.At337.Block101099.checked
#print axioms MO239499.At337.Block100099.checked
#print axioms MO239499.At337.Block99099.checked
#print axioms MO239499.At337.Block98099.checked
#print axioms MO239499.At337.Block97099.checked
#print axioms MO239499.At337.Block96099.checked
#print axioms MO239499.At337.Block95099.checked
#print axioms MO239499.At337.Block94099.checked
#print axioms MO239499.At337.Block93099.checked
#print axioms MO239499.At337.Block92099.checked
#print axioms MO239499.At337.Block91099.checked
#print axioms MO239499.At337.Block90099.checked
#print axioms MO239499.At337.Block89099.checked
#print axioms MO239499.At337.Block88099.checked
#print axioms MO239499.At337.Block87099.checked
#print axioms MO239499.At337.Block86099.checked
#print axioms MO239499.At337.Block85099.checked
#print axioms MO239499.At337.Block84099.checked
#print axioms MO239499.At337.Block83099.checked
#print axioms MO239499.At337.Block82099.checked
#print axioms MO239499.At337.Block81099.checked
#print axioms MO239499.At337.Block80099.checked
#print axioms MO239499.At337.Block79099.checked
#print axioms MO239499.At337.Block78099.checked
#print axioms MO239499.At337.Block77099.checked
#print axioms MO239499.At337.Block76099.checked
#print axioms MO239499.At337.Block75099.checked
#print axioms MO239499.At337.Block74099.checked
#print axioms MO239499.At337.Block73099.checked
#print axioms MO239499.At337.Block72099.checked
#print axioms MO239499.At337.Block71099.checked
#print axioms MO239499.At337.Block70099.checked
#print axioms MO239499.At337.Block69099.checked
#print axioms MO239499.At337.Block68099.checked
#print axioms MO239499.At337.Block67099.checked
#print axioms MO239499.At337.Block66099.checked
#print axioms MO239499.At337.Block65099.checked
#print axioms MO239499.At337.Block64099.checked
#print axioms MO239499.At337.Block63099.checked
#print axioms MO239499.At337.Block62099.checked
#print axioms MO239499.At337.Block61099.checked
#print axioms MO239499.At337.Block60099.checked
#print axioms MO239499.At337.Block59099.checked
#print axioms MO239499.At337.Block58099.checked
#print axioms MO239499.At337.Block57099.checked
#print axioms MO239499.At337.Block56099.checked
#print axioms MO239499.At337.Block55099.checked
#print axioms MO239499.At337.Block54099.checked
#print axioms MO239499.At337.Block53099.checked
#print axioms MO239499.At337.Block52099.checked
#print axioms MO239499.At337.Block51099.checked
#print axioms MO239499.At337.Block50099.checked
#print axioms MO239499.At337.Block49099.checked
#print axioms MO239499.At337.Block48099.checked
#print axioms MO239499.At337.Block47099.checked
#print axioms MO239499.At337.Block46099.checked
#print axioms MO239499.At337.Block45099.checked
#print axioms MO239499.At337.Block44099.checked
#print axioms MO239499.At337.Block43099.checked
#print axioms MO239499.At337.Block42099.checked
#print axioms MO239499.At337.Block41099.checked
#print axioms MO239499.At337.Block40099.checked
#print axioms MO239499.At337.Block39099.checked
#print axioms MO239499.At337.Block38099.checked
#print axioms MO239499.At337.Block37099.checked
#print axioms MO239499.At337.Block36099.checked
#print axioms MO239499.At337.Block35099.checked
#print axioms MO239499.At337.Block34099.checked
#print axioms MO239499.At337.Block33099.checked
#print axioms MO239499.At337.Block32099.checked
#print axioms MO239499.At337.Block31099.checked
#print axioms MO239499.At337.Block30099.checked
#print axioms MO239499.At337.Block29099.checked
#print axioms MO239499.At337.Block28099.checked
#print axioms MO239499.At337.Block27099.checked
#print axioms MO239499.At337.Block26099.checked
#print axioms MO239499.At337.Block25099.checked
#print axioms MO239499.At337.Block24099.checked
#print axioms MO239499.At337.Block23099.checked
#print axioms MO239499.At337.Block22099.checked
#print axioms MO239499.At337.Block21099.checked
#print axioms MO239499.At337.Block20099.checked
#print axioms MO239499.At337.Block19099.checked
#print axioms MO239499.At337.Block18099.checked
#print axioms MO239499.At337.Block17099.checked
#print axioms MO239499.At337.Block16099.checked
#print axioms MO239499.At337.Block15099.checked
#print axioms MO239499.At337.Block14099.checked
#print axioms MO239499.At337.Block13099.checked
#print axioms MO239499.At337.Block12099.checked
#print axioms MO239499.At337.Block11099.checked
#print axioms MO239499.At337.Block10099.checked
#print axioms MO239499.At337.Block9099.checked
#print axioms MO239499.At337.Block8099.checked
#print axioms MO239499.At337.Block7099.checked
#print axioms MO239499.At337.Block6099.checked
#print axioms MO239499.At337.Block5099.checked
#print axioms MO239499.At337.Block4099.checked
#print axioms MO239499.At337.Block3099.checked
#print axioms MO239499.At337.Block2099.checked
#print axioms MO239499.At337.Block1424.checked
#print axioms MO239499.At337.Block749.checked
#print axioms MO239499.At337.Block74.checked
