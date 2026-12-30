import MO239499Five

/-!
Restate the claims with the five pairs and the three-factor product written
out. These tests deliberately avoid using Retro.large and CurvePairs.N
in their conclusions. All three class bounds must be supplied internally.
-/

namespace MO239499.ClaimTests
open MO239499.Normalized MO239499.Exceptional MO239499.Nodal

example {s n : ℤ} (h : 4 + n^2 = (36*s+1)*(4*s+1)*(196*s+1)) :
    (17 : ℤ) ∣ 196*s+1 := by
  apply At49.Count.last_factor (n := n)
  unfold Square
  rw [h]
  ring

example :
    Finite (Classes (E 499 26019 (-583443))) ∧
    Nat.card (Classes (E 499 26019 (-583443))) ≤ 4 :=
  At49.Count.upper

example {s u v z n : ℕ} (hs : s.Prime) (hmin : 17 < s)
    (hu : u%6 = 1) (hv : v%6 = 1) (hne : u ≠ v)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (hz : z*u*v = (36*s+1)*(u+v)+9)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) :
    259 ≤ u*v ∧
      (463 ≤ u*v ∨ (u,v) ∈ [(1,259),(1,331),(1,337),(1,349),(1,379)] ∨
                   (v,u) ∈ [(1,259),(1,331),(1,337),(1,349),(1,379)]) :=
  ⟨Retro.normalized_259_unconditional hs hmin hu hv hne hp hq hr hz he,
   Retro.five_or_bound_unconditional hs hmin hu hv hne hp hq hr hz he⟩

example {s p q r n : ℕ} (x : Case p q r n) (hm : multiplier p n = 3)
    (hp : p = 36*s+1) (hs : s.Prime) (hne : q ≠ r) :
    ∃ u v z : ℕ, Triple s p q r u v z ∧
      (463 ≤ u*v ∨ (u,v) ∈ [(1,259),(1,331),(1,337),(1,349),(1,379)] ∨
                   (v,u) ∈ [(1,259),(1,331),(1,337),(1,349),(1,379)]) :=
  Retro.exceptional_five_unconditional x hm hp hs hne

end MO239499.ClaimTests

#print axioms MO239499.At13.Descent.bound
#print axioms MO239499.At13.Cover.unit_cover
#print axioms MO239499.Retro.seven_count
#print axioms MO239499.Retro.seven_or_bound
#print axioms MO239499.Retro.exceptional_seven
#print axioms MO239499.At13.descent_bound
#print axioms MO239499.At13.five_of_square
#print axioms MO239499.Retro.seven_or_bound_unconditional
#print axioms MO239499.Retro.exceptional_seven_unconditional
#print axioms MO239499.Split217.eight_classes
#print axioms MO239499.Split217.five_dvd_of_pair
#print axioms MO239499.Split217.SmallIdeals.representative
#print axioms MO239499.Split217.PrimeNorm.divisor_power
#print axioms MO239499.Split217.PrimeNorm.test_iff
#print axioms MO239499.Split217.CubeTable.complete
#print axioms MO239499.Split217.CubeTable.witness
#print axioms MO239499.Split217.Certified.ker_cube
#print axioms MO239499.Split217.Certified.generator
#print axioms MO239499.Split217.Certified.prime_norm_test
#print axioms MO239499.Split217.Certified.class_cube
#print axioms MO239499.Split217.Certified.upper
#print axioms MO239499.Split217.Certified.five_dvd
#print axioms MO239499.Retro.six_count
#print axioms MO239499.Retro.keep_six
#print axioms MO239499.Retro.six_or_bound
#print axioms MO239499.Retro.exceptional_six
#print axioms MO239499.Retro.six_or_bound_unconditional
#print axioms MO239499.Retro.exceptional_six_unconditional
#print axioms MO239499.At49.Norm.class_eq_iff_field
#print axioms MO239499.At49.FourBound.cover
#print axioms MO239499.At49.FourBound.subset_four
#print axioms MO239499.At49.FourBound.at_most_four
#print axioms MO239499.At49.Three.eight_classes
#print axioms MO239499.At49.Three.factor_of_bound
#print axioms MO239499.At49.Halve.halve
#print axioms MO239499.At49.Chord.product
#print axioms MO239499.At49.Chord.cl_eq
#print axioms MO239499.At49.Count.representative
#print axioms MO239499.At49.Count.inject_affine
#print axioms MO239499.At49.Count.upper
#print axioms MO239499.At49.Count.last_factor
#print axioms MO239499.Retro.five_count
#print axioms MO239499.Retro.factor49
#print axioms MO239499.Retro.keep_five
#print axioms MO239499.Retro.five_or_bound
#print axioms MO239499.Retro.exceptional_five
#print axioms MO239499.Retro.normalized_259
#print axioms MO239499.Retro.five_or_bound_unconditional
#print axioms MO239499.Retro.exceptional_five_unconditional
#print axioms MO239499.Retro.normalized_259_unconditional
