import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.RingTheory.Norm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# MO 239499 · Arithmetic of the cubic field at 337

Alienchisel · On ordinarybob’s R3 refined by 1-13rm0d.
The norm lemmas from the proof at 13 have separate names here.
This module can be built independently of the five-pair proof.
-/

-- Core337.lean
section

/-!
# MO 239499 · Local descent at 337

Alienchisel, 30 December 2026. Reuses the two-factor denominator
argument of FieldTest49 on ordinarybob's R3, refined by 1-13rm0d.
No rank, class number or global square-class cover is assumed here.
-/

namespace MO239499.At337.Local
open scoped NumberField

def f {R : Type*} [CommRing R] (x : R) : R :=
  x^3 + 3379*x^2 + 1052451*x - 27597267

def theta {R : Type*} [CommRing R] (t m : R) : R := 2*m - 5*t - 1124

structure Table {R : Type*} [CommRing R] (t m : R) : Prop where
  tt : t^2 = 33561 - 130*t + 6*m
  tm : t*m = 14161 - 53*t + 131*m
  mm : m^2 = 319548 + 1203*t + 52*m

theorem theta_sq {R : Type*} [CommRing R] {t m : R} (h : Table t m) :
    (theta t m)^2 = 3097373 + 13862*t - 6758*m := by
  unfold theta
  linear_combination 25*h.tt - 20*h.tm + 4*h.mm

theorem root {R : Type*} [CommRing R] {t m : R} (h : Table t m) :
    f (theta t m) = 0 := by
  unfold f
  rw [pow_succ _ 2, theta_sq h]
  unfold theta
  linear_combination -69310*h.tt + 61514*h.tm - 13516*h.mm

def quad {R : Type*} [CommRing R] (s a b : R) : R :=
  a^2 + (s + 3379)*a*b + (s^2 + 3379*s + 1052451)*b^2

theorem factor {R : Type*} [CommRing R] (x s : R) :
    (x-s) * quad s x 1 = f x - f s := by
  unfold f quad
  ring

private theorem cancel {F : Type*} [Field F] {u z : F}
    (hz : z ≠ 0) (h : IsSquare (u * (z*z))) : IsSquare u := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r/z, ?_⟩
  rw [div_mul_div_comm]
  exact (eq_div_iff (mul_ne_zero hz hz)).mpr hr

def Test {F : Type*} [Field F] (s : F) : Prop :=
  s + 3379 = 0 ∧ s^2 + 3379*s + 1052451 = 0 ∧ ∃ d : F, d ≠ 0 ∧ -s = d*d

theorem local_test {F : Type*} [Field F] {s a b u : F} (ht : Test s)
    (hc : IsCoprime a b) (h₁ : IsSquare (u * (b * (a-s*b))))
    (h₂ : IsSquare (u * quad s a b)) : IsSquare u := by
  obtain ⟨h,h',d,hd,ed⟩ := ht
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      obtain ⟨r,t,eq⟩ := hc
      rw [ha,hb,mul_zero,mul_zero,add_zero] at eq
      exact zero_ne_one eq
    have eq : b * (a-s*b) = (d*b) * (d*b) := by
      rw [ha]
      linear_combination b^2 * ed
    rw [eq] at h₁
    exact cancel (mul_ne_zero hd hb) h₁
  · have eq : quad s a b = a*a := by
      unfold quad
      rw [h,h']
      ring
    rw [eq] at h₂
    exact cancel ha h₂

variable {K : Type*} [Field K]

/-- The two integral squares used over both residue rings. -/
theorem integral_tests [CharZero K] {s u : 𝓞 K} (hs : f s = 0)
    {x y : ℚ} (hcurve : y^2 = f x) (hne : (x : K) ≠ (s : K))
    (hu : IsSquare ((u : K) * ((x : K) - (s : K)))) :
    IsSquare (u * ((x.den : 𝓞 K) * (x.num-s*x.den))) ∧
    IsSquare (u * quad s x.num x.den) := by
  let a : 𝓞 K := x.num
  let b : 𝓞 K := x.den
  have ha : (a : K) = (x : K)*(b : K) := by
    change algebraMap (𝓞 K) K (x.num : 𝓞 K) = (x : K)*algebraMap (𝓞 K) K (x.den : 𝓞 K)
    rw [map_intCast,map_natCast]
    exact_mod_cast (Rat.mul_den_eq_num x).symm
  have hf : f (s : K) = 0 := by
    have h := congrArg (algebraMap (𝓞 K) K) hs
    unfold f at h ⊢
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using h
  have hy : (y : K)^2 = f (x : K) := by
    unfold f at hcurve ⊢
    exact_mod_cast hcurve
  have hp : ((x : K)-(s : K)) * quad (s : K) x 1 = (y : K)^2 := by
    rw [factor,hf,sub_zero,hy]
  obtain ⟨r,hr⟩ := hu
  have hq : IsSquare ((u : K) * quad (s : K) x 1) := by
    refine ⟨r*((y : K)/((x : K)-(s : K))), ?_⟩
    rw [mul_mul_mul_comm, ← hr, ← pow_two, div_pow, ← hp]
    have hn := sub_ne_zero.mpr hne
    field_simp
  have integral (v : 𝓞 K) (hv : IsSquare (v : K)) : IsSquare v := by
    obtain ⟨z, hz⟩ := hv
    have hi : IsIntegral ℤ z := by
      apply IsIntegral.of_pow (by decide : 0 < 2)
      rw [pow_two, ← hz]
      exact NumberField.RingOfIntegers.isIntegral_coe v
    exact ⟨⟨z,hi⟩,NumberField.RingOfIntegers.ext hz⟩
  constructor
  · apply integral
    change IsSquare (algebraMap (𝓞 K) K (u * (b * (a-s*b))))
    simp only [map_mul,map_sub]
    change IsSquare ((u : K) * ((b : K) * ((a : K)-(s : K)*(b : K))))
    rw [ha]
    refine ⟨r*(b : K), ?_⟩
    linear_combination (b : K)^2 * hr
  · apply integral
    change IsSquare (algebraMap (𝓞 K) K (u * quad s a b))
    unfold quad
    simp only [map_add,map_pow,map_mul,map_ofNat]
    change IsSquare ((u : K) * quad (s : K) (a : K) (b : K))
    rw [ha]
    obtain ⟨v,hv⟩ := hq
    refine ⟨v*(b : K), ?_⟩
    unfold quad at hv ⊢
    linear_combination (b : K)^2 * hv
/-- A representative passes the simple-root test for every reduced rational x. -/
theorem necessary [CharZero K] {F : Type*} [Field F] (ρ : 𝓞 K →+* F)
    {s u : 𝓞 K} (hs : f s = 0) (ht : Test (ρ s))
    {x y : ℚ} (hcurve : y^2 = f x) (hne : (x : K) ≠ (s : K))
    (hu : IsSquare ((u : K) * ((x : K) - (s : K)))) : IsSquare (ρ u) := by
  let a : 𝓞 K := x.num
  let b : 𝓞 K := x.den
  have cop : IsCoprime a b := by
    simpa only [a,b,Int.cast_natCast] using (x.isCoprime_num_den.intCast (R := 𝓞 K))
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := integral_tests hs hcurve hne hu
  have h₁ : IsSquare (ρ (u * (b * (a-s*b)))) := ⟨ρ v, by rw [← map_mul, ← hv]⟩
  have h₂ : IsSquare (ρ (u * quad s a b)) := ⟨ρ w, by rw [← map_mul, ← hw]⟩
  simp only [map_mul,map_sub] at h₁
  rw [map_mul] at h₂
  have hmap : ρ (quad s a b) = quad (ρ s) (ρ a) (ρ b) := by
    simp only [quad,map_mul,map_pow,map_add,map_ofNat]
  rw [hmap] at h₂
  exact local_test ht (cop.map ρ) h₁ h₂

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- There are no rational roots, by the projective test modulo 11. -/
theorem no_root (x : ℚ) : f x ≠ 0 := by
  intro hx
  have h : x.num^3 + 3379*x.num^2*(x.den:ℤ) + 1052451*x.num*(x.den:ℤ)^2 -
      27597267*(x.den:ℤ)^3 = 0 := by
    unfold f at hx
    have hc : (x.num:ℚ)^3 + 3379*(x.num:ℚ)^2*(x.den:ℚ) + 1052451*(x.num:ℚ)*(x.den:ℚ)^2 -
        27597267*(x.den:ℚ)^3 = 0 := by
      rw [← Rat.mul_den_eq_num x]
      linear_combination (x.den : ℚ)^3 * hx
    exact_mod_cast hc
  have h₀ := congrArg (Int.castRingHom (ZMod 11)) h
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat,Int.coe_castRingHom] at h₀
  have all : ∀ a b : ZMod 11, a^3 + 3379*a^2*b + 1052451*a*b^2 - 27597267*b^3 = 0 →
      a = 0 ∧ b = 0 := by decide +kernel
  obtain ⟨ha,hb⟩ := all _ _ h₀
  exact (x.isCoprime_num_den.intCast (R := ZMod 11)).ne_zero_or_ne_zero.elim
    (fun h' => h' ha) (fun h' => h' hb)

theorem ne_theta [CharZero K] {t m : 𝓞 K} (ht : Table t m) (x : ℚ) :
    (x : K) ≠ ((theta t m : 𝓞 K) : K) := by
  intro h
  have h₁ : f (x : K) = 0 := by
    rw [h]
    have hh := congrArg (algebraMap (𝓞 K) K) (root ht)
    unfold f at hh ⊢
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using hh
  apply no_root x
  unfold f at h₁ ⊢
  exact_mod_cast h₁

end MO239499.At337.Local

end

-- ModFour337.lean
section

/-!
# The modulus-four obstruction at 337

All operations in the chosen integral basis are explicit. The reduction of
a square can be checked in 64 cases. The obstruction needs both factors,
since the first can vanish when the denominator is even.
-/

namespace MO239499.At337.Local
open scoped NumberField

abbrev Vec3 (R : Type*) := R × R × R
abbrev Four := ZMod 4

def mulV {R : Type*} [CommRing R] (u v : Vec3 R) : Vec3 R :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  (a*x + 33561*b*y + 14161*(b*z+c*y) + 319548*c*z,
   a*y + b*x - 130*b*y - 53*(b*z+c*y) + 1203*c*z,
   a*z + c*x + 6*b*y + 131*(b*z+c*y) + 52*c*z)

def value {R : Type*} [CommRing R] (t m : R) (u : Vec3 ℤ) : R :=
  (u.1:R) + (u.2.1:R)*t + (u.2.2:R)*m

theorem value_mul {R : Type*} [CommRing R] {t m : R} (h : Table t m)
    (u v : Vec3 ℤ) : value t m (mulV u v) = value t m u * value t m v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  simp only [value, mulV]
  push_cast
  linear_combination -(b:R)*y*h.tt - ((b:R)*z+c*y)*h.tm - (c:R)*z*h.mm

/-- The two units, a generator of an ideal square multiplied by the second
unit, and the known point. All coordinates are in the basis 1,t,m. -/
def unitA {R : Type*} [CommRing R] : Vec3 R :=
  (126000451675586735880588420907100334098538005712637924,
   413710094816601663298903063003562952547293861106079,
   267644941117775360923636610569113525844348237531440)

def unitB {R : Type*} [CommRing R] : Vec3 R :=
  (94801498353497325638852363589835957689351565760578116901191030199387537519349563984851152480629626040316727287040045004762897339253146186104533874882113279943105267113903384656672178882719912921174056850114984840296309253508397596299820799460932838,
   311271399038805477041170762355730026976073010839864844754786073204403271153214770125881131349303131729527144667209147913618191102215575070429645325244331472681343413634151658170380654096977419397114799723901100005389175761337861500131714522673831,
   201373416581290334808261272998664328229335469577142825179213128471982693105495319448294499673382523318369682988308106414216690539631729202990155902945810939620400128559942025121576221261916495500423248458376632884275090671851838413716592364884506)

def twist {R : Type*} [CommRing R] : Vec3 R :=
  (-3306355681446429897673968281583942026817098454108777294152257233319472102859300301064150421226965793135669891432655099505257428170967171115447250725511534513743,
   -14860387748463687341609679974220143234683319337634682731924621079500030892186903695351466660419489066537008624817421271052116690925752399386933193439487582436,
   7432972069584721493223694681651650923502868057909976184540743734878598915854265068683205821116233656910005191982966259050695078517390831812450008277692269604)

def known {R : Type*} [CommRing R] : Vec3 R :=
  (12514979125,
   14011380,
   -5604552)

/-- The fourth generator is the known point's difference times a square. -/
theorem known_value {R : Type*} [CommRing R] (t m : R) :
    value t m known = 9365220901 - 1674^2 * theta t m := by
  simp only [value, known, theta]
  push_cast
  ring

theorem known_point :
    (1314793933724933 / 1674^3 : ℚ)^2 = f (9365220901 / 1674^2) := by
  norm_num [f]

def firstV {R : Type*} [CommRing R] (a b : R) : Vec3 R :=
  (a*b + 1124*b^2, 5*b^2, -2*b^2)

def otherV {R : Type*} [CommRing R] (a b : R) : Vec3 R :=
  (a^2 + 2255*a*b + 351828*b^2,
    -5*a*b + (-3033)*b^2, 2*a*b)

theorem val_first {R : Type*} [CommRing R] (t m : R) (a b : ℤ) :
    value t m (firstV a b) = b * (a - theta t m*b) := by
  simp only [value, firstV, theta]
  push_cast
  ring

theorem val_other {R : Type*} [CommRing R] {t m : R} (h : Table t m) (a b : ℤ) :
    value t m (otherV a b) = quad (theta t m) a b := by
  unfold quad
  rw [theta_sq h]
  simp only [value, otherV, theta]
  push_cast
  ring

def red4 (v : Vec3 ℤ) : Vec3 Four := (v.1,v.2.1,v.2.2)

theorem red_mul (u v : Vec3 ℤ) :
    red4 (mulV u v) = mulV (red4 u) (red4 v) := by
  simp [red4, mulV]

theorem red_first (a b : ℤ) : red4 (firstV a b) = firstV (a : Four) b := by
  simp [red4, firstV]

theorem red_other (a b : ℤ) : red4 (otherV a b) = otherV (a : Four) b := by
  simp [red4, otherV]

/-- It suffices here to list a superset of the possible squares. -/
def possible (v : Vec3 Four) : Prop :=
  v = (0,0,0) ∨ v = (1,0,0) ∨ v = (2,0,2) ∨ v = (1,3,2) ∨
  v = (0,3,0) ∨ v = (3,3,0) ∨ v = (1,2,2) ∨ v = (0,1,2)

theorem squares : ∀ i j k : Four, possible (mulV (i,j,k) (i,j,k)) := by
  unfold possible
  decide +kernel

theorem incompatible : ∀ a b : Four, (a.val % 2 = 1 ∨ b.val % 2 = 1) →
    possible (mulV (2,3,2) (firstV a b)) →
    possible (mulV (2,3,2) (otherV a b)) → False := by
  unfold possible
  decide +kernel

theorem odd (a b : ℤ) (hab : IsCoprime a b) :
    (a : Four).val % 2 = 1 ∨ (b : Four).val % 2 = 1 := by
  obtain ⟨r,s,h⟩ := hab
  have he := congrArg (Int.castRingHom Four) h
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom] at he
  have test : ∀ i j r s : Four, r*i+s*j = 1 → i.val % 2 = 1 ∨ j.val % 2 = 1 := by
    decide +kernel
  exact test _ _ _ _ he

structure Basis3 {R : Type*} [CommRing R] (t m : R) : Prop where
  table : Table t m
  bij : Function.Bijective (value t m)

theorem square4 {R : Type*} [CommRing R] {t m : R} (hb : Basis3 t m)
    {u v : Vec3 ℤ} (h : IsSquare (value t m u * value t m v)) :
    possible (mulV (red4 u) (red4 v)) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,rfl⟩ := hb.bij.2 z
  rw [← value_mul hb.table, ← value_mul hb.table] at hz
  have he := congrArg red4 (hb.bij.1 hz)
  rw [red_mul, red_mul] at he
  rw [he]
  exact squares _ _ _

theorem at_four {K : Type*} [Field K] [CharZero K] {t m : 𝓞 K} (hb : Basis3 t m)
    {u : Vec3 ℤ} {x y : ℚ} (hcurve : y^2 = f x)
    (hu : IsSquare (((value t m u : 𝓞 K) : K) * ((x : K) - ((theta t m : 𝓞 K) : K)))) :
    red4 u ≠ (2,3,2) := by
  intro h
  obtain ⟨h₁,h₂⟩ := integral_tests (root hb.table) hcurve (ne_theta hb.table x) hu
  have hleft : IsSquare (value t m u * value t m (firstV x.num (x.den : ℤ))) := by
    rw [val_first, Int.cast_natCast]
    exact h₁
  have hright : IsSquare (value t m u * value t m (otherV x.num (x.den : ℤ))) := by
    rw [val_other hb.table, Int.cast_natCast]
    exact h₂
  have e₁ := square4 hb hleft
  have e₂ := square4 hb hright
  rw [h,red_first] at e₁
  rw [h,red_other] at e₂
  exact incompatible _ _ (odd x.num x.den x.isCoprime_num_den) e₁ e₂

end MO239499.At337.Local

end

-- Local337.lean
section

/-!
# The three local tests at 337

The square class of an affine point, if covered by the sixteen trial
weights, is represented either by one or by the known point. This is
a conditional filter. The integral basis, the two maps and the global
cover have separate proof obligations.
-/

namespace MO239499.At337.Local
open scoped NumberField

/-- A flag switches on its factor. -/
def useV (i : Bool) (v : Vec3 ℤ) : Vec3 ℤ := if i then v else (1,0,0)

def weight (i j k l : Bool) : Vec3 ℤ :=
  mulV (useV i unitA) (mulV (useV j unitB) (mulV (useV k twist) (useV l known)))

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (t m : R) (v : Vec3 ℤ) : ρ (value t m v) = value (ρ t) (ρ m) v := by
  simp only [value,map_add,map_mul,map_intCast]

theorem map_theta {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (t m : R) : ρ (theta t m) = theta (ρ t) (ρ m) := by
  simp only [theta,map_mul,map_sub,map_ofNat]

theorem Table.map {R S : Type*} [CommRing R] [CommRing S] {t m : R}
    (ht : Table t m) (ρ : R →+* S) : Table (ρ t) (ρ m) := by
  constructor
  · simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using congrArg ρ ht.tt
  · simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using congrArg ρ ht.tm
  · simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using congrArg ρ ht.mm

local instance prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem three : Test (theta (2 : ZMod 3) 1) := by
  unfold Test
  decide +kernel

theorem eliminateA : ∀ i j k l : Bool, ∀ y : ZMod 3,
    value (2:ZMod 3) 1 (weight i j k l) = y*y → i = false := by
  decide +kernel

theorem eliminateB : ∀ k l : Bool, red4 (weight false true k l) = (2,3,2) := by
  decide +kernel

theorem real_sign {t m : ℝ} (ht : Table t m) (lo : 119 < t) (hi : t < 120) :
    theta t m ≤ -2800 ∧ value t m twist < 0 ∧ 0 < value t m known := by
  have h : m < -590 := by
    nlinarith only [ht.tt, hi, mul_pos (sub_pos.mpr hi) (show 0 < 120 + t by linarith only [lo])]
  refine ⟨?_,?_,?_⟩
  · unfold theta
    linarith only [lo,h]
  · simp only [value,twist]
    push_cast
    linarith only [lo,h]
  · simp only [value, known]
    push_cast
    linarith only [lo,h]

/-- The leftmost real root lies strictly below every rational abscissa on the curve. -/
theorem above_root {s : ℝ} (hs : s ≤ -2800) (hf : f s = 0)
    {x y : ℚ} (h : y^2 = f x) : s < (x : ℝ) := by
  have hx : f (x : ℝ) ≠ 0 := by
    have H := no_root x
    unfold f at H ⊢
    exact_mod_cast H
  have hy : (y:ℝ)^2 = f (x : ℝ) := by
    unfold f at h ⊢
    exact_mod_cast h
  by_contra! hh
  have hlt : (x:ℝ) < s := hh.lt_of_ne (fun e => hx (by rw [e,hf]))
  have hq : 0 < quad s (x : ℝ) 1 := by
    have H : 0 ≤ ((x:ℝ)+2800)*(s+2800) := mul_nonneg_of_nonpos_of_nonpos
      (by linarith only [hh,hs]) (by linarith only [hs])
    unfold quad
    nlinarith only [sq_nonneg ((x:ℝ)+2800), sq_nonneg (s+2800),H,hh,hs]
  have H := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hq
  rw [factor,hf,sub_zero,← hy] at H
  exact not_lt_of_ge (sq_nonneg _) H

variable {K : Type*} [Field K] [CharZero K]

structure Places (t m : 𝓞 K) where
  at3 : 𝓞 K →+* ZMod 3
  h3t : at3 t = 2
  h3m : at3 m = 1
  σ : K →+* ℝ
  lo : 119 < σ (t : K)
  hi : σ (t : K) < 120

theorem real_test {t m : 𝓞 K} (ht : Table t m) (pl : Places t m)
    {x y : ℚ} (h : y^2 = f x) {u : 𝓞 K}
    (hu : IsSquare ((u:K) * ((x:K)-((theta t m : 𝓞 K) : K)))) :
    0 ≤ pl.σ (u:K) := by
  let ρ := pl.σ.comp (algebraMap (𝓞 K) K)
  have htab := ht.map ρ
  have hc := above_root (real_sign htab pl.lo pl.hi).1 (root htab) h
  rw [← map_theta ρ] at hc
  obtain ⟨w,hw⟩ := hu
  have he := congrArg pl.σ hw
  rw [map_mul,map_mul,map_sub,map_ratCast] at he
  by_contra! hneg
  have hj := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hc)
  change pl.σ (u:K) * ((x:ℝ) - pl.σ ((theta t m : 𝓞 K) : K)) < 0 at hj
  rw [he] at hj
  exact not_lt_of_ge (mul_self_nonneg _) hj

theorem passes {t m : 𝓞 K} (hb : Basis3 t m) (pl : Places t m)
    {x y : ℚ} (h : y^2 = f x) {i j k l : Bool}
    (hu : IsSquare (((value t m (weight i j k l) : 𝓞 K) : K) * ((x:K) - ((theta t m : 𝓞 K) : K)))) :
    i = false ∧ j = false ∧ k = false := by
  have ha := necessary pl.at3 (root hb.table)
    (by rw [map_theta,pl.h3t,pl.h3m]; exact three) h (ne_theta hb.table x) hu
  rw [map_value,pl.h3t,pl.h3m] at ha
  obtain ⟨r,hr⟩ := ha
  obtain rfl := eliminateA i j k l r hr
  have hj : j = false := by
    cases j
    · rfl
    · exact False.elim (at_four hb h hu (eliminateB k l))
  subst j
  refine ⟨rfl,rfl,?_⟩
  cases k
  · rfl
  · have hu' := real_test hb.table pl h hu
    let ρ := pl.σ.comp (algebraMap (𝓞 K) K)
    change 0 ≤ ρ (value t m (weight false false true l)) at hu'
    rw [map_value] at hu'
    have ht := hb.table.map ρ
    have ⟨_,hn,hp⟩ := real_sign ht pl.lo pl.hi
    have h1 : value (ρ t) (ρ m) (1,0,0) = 1 := by simp [value]
    cases l
    · simp only [weight, useV, Bool.false_eq_true, ↓reduceIte, value_mul ht, h1, one_mul,
        mul_one] at hu'
      exact False.elim ((not_lt_of_ge hu') hn)
    · simp only [weight, useV, Bool.false_eq_true, ↓reduceIte, value_mul ht, h1, one_mul] at hu'
      exact False.elim ((not_lt_of_ge hu') (mul_neg_of_neg_of_pos hn hp))

/-- Pointwise cover by the proposed products, still to be proved globally. -/
def Covered (t m : 𝓞 K) (x : ℚ) : Prop :=
  ∃ i j k l : Bool, IsSquare (((value t m (weight i j k l) : 𝓞 K) : K) * ((x:K) - ((theta t m : 𝓞 K) : K)))

theorem two_of_covered {t m : 𝓞 K} (hb : Basis3 t m) (pl : Places t m)
    {x y : ℚ} (h : y^2 = f x) (hc : Covered t m x) :
    IsSquare ((x:K) - ((theta t m : 𝓞 K) : K)) ∨
    IsSquare (((value t m known : 𝓞 K) : K) * ((x:K) - ((theta t m : 𝓞 K) : K))) := by
  obtain ⟨i,j,k,l,hu⟩ := hc
  obtain ⟨rfl,rfl,rfl⟩ := passes hb pl h hu
  have h1 : value t m (1,0,0) = 1 := by simp [value]
  have hcoe : ((1 : 𝓞 K) : K) = 1 := rfl
  cases l
  · left
    simpa only [weight,useV,Bool.false_eq_true,↓reduceIte,value_mul hb.table,
      h1,one_mul,hcoe] using hu
  · right
    simpa only [weight,useV,Bool.false_eq_true,↓reduceIte,value_mul hb.table,h1,one_mul] using hu

end MO239499.At337.Local

end

-- Odd337.lean
section

/-!
# MO 239499 · The odd part of the discriminant at 337

Use two short Lucas certificates with base 2. This avoids a large
trial-division proof inside the integral-basis argument.
-/

namespace MO239499.At337.Cubic

private theorem factor_prime : Nat.Prime 1973227517 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 1973227517) ^ 1973227516 = 1
    reduce_mod_char
  · intro q hq h
    have hd : q ∣ (2 * 2 * 13 * 43 * 882481 : ℕ) := h
    simp only [hq.dvd_mul, or_self, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 882481)] at hd
    rcases hd with ((rfl|rfl)|rfl)|rfl
    · change (2 : ZMod 1973227517) ^ 986613758 ≠ 1
      reduce_mod_char
      decide +kernel
    · change (2 : ZMod 1973227517) ^ 151786732 ≠ 1
      reduce_mod_char
      decide +kernel
    · change (2 : ZMod 1973227517) ^ 45889012 ≠ 1
      reduce_mod_char
      decide +kernel
    · change (2 : ZMod 1973227517) ^ 2236 ≠ 1
      reduce_mod_char
      decide +kernel

theorem odd_prime : Nat.Prime 71036190613 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 71036190613) ^ 71036190612 = 1
    reduce_mod_char
  · intro q hq h
    have hd : q ∣ (2 * 2 * (3 * 3) * 1973227517 : ℕ) := h
    simp only [hq.dvd_mul, or_self, Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq factor_prime] at hd
    rcases hd with (rfl|rfl)|rfl
    · change (2 : ZMod 71036190613) ^ 35518095306 ≠ 1
      reduce_mod_char
      decide +kernel
    · change (2 : ZMod 71036190613) ^ 23678730204 ≠ 1
      reduce_mod_char
      decide +kernel
    · change (2 : ZMod 71036190613) ^ 36 ≠ 1
      reduce_mod_char
      decide +kernel

end MO239499.At337.Cubic

end

-- Cubic337.lean
section

/-!
# MO 239499 · Cubic field at 337

Alienchisel, 30 December 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapted from Alienchisel's Places49. The discriminant and coordinate
argument below strengthens apullin's factor lemma, as in that proof.

Here w = 1 - 2t + m. The constant term of its monic polynomial is
positive, hence the negative constant in the multiplication law.
-/

noncomputable section
namespace MO239499.At337.Cubic
open scoped NumberField
open Polynomial Module
open MO239499.At337.Local

def cubic {R : Type*} [CommRing R] (x : R) : R :=
  x^3 - 596392*x + 177274290

def poly (R : Type) [CommRing R] : R[X] :=
  X^3 - C 596392 * X + C 177274290

variable (R : Type) [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem monic : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_three : (poly R).natDegree = 3 := by
  unfold poly
  compute_degree!

/-- Eisenstein at 2, also useful for determining the integral basis. -/
theorem eisenstein : (poly ℤ).IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [(monic ℤ).leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [degree_three] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [poly,coeff_X_pow,coeff_X]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [poly,coeff_X_pow,coeff_X]

theorem irreducible_int : Irreducible (poly ℤ) := by
  have hp : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr (by norm_num)
  exact eisenstein.irreducible hp (monic ℤ).isPrimitive (by rw [degree_three]; decide)

theorem irreducible_rat : Irreducible (poly ℚ) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic ℤ).isPrimitive).mp irreducible_int
  simpa only [poly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_C,map_X,Int.coe_castRingHom,Int.cast_ofNat] using h

instance irreducibleFact : Fact (Irreducible (poly ℚ)) := ⟨irreducible_rat⟩

abbrev K := AdjoinRoot (poly ℚ)

abbrev gen := AdjoinRoot.root (poly R)

omit [Nontrivial R] in
theorem eval_cubic {S : Type} [CommRing S] [Algebra R S] (x : S) :
    aeval x (poly R) = cubic x := by
  simp [poly,cubic,map_ofNat]

omit [Nontrivial R] in
theorem gen_eq : cubic (gen R) = 0 := by
  rw [← eval_cubic R, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

def powerBasis3 : Basis (Fin 3) R (AdjoinRoot (poly R)) :=
  (AdjoinRoot.powerBasis' (monic R)).basis.reindex (finCongr (degree_three R))

theorem powerBasis3_apply (i : Fin 3) :
    powerBasis3 R i = gen R ^ (i:ℕ) := by
  rw [powerBasis3,Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis'_gen]
  rfl

instance numberField : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis (powerBasis3 ℚ)

theorem finrank_three : Module.finrank ℚ K = 3 := by
  rw [Module.finrank_eq_card_basis (powerBasis3 ℚ), Fintype.card_fin]

/-- Determinant for a + b w + c w² with w³ = 596392 w - 177274290. -/
def normForm (a b c : ℤ) : ℤ :=
  a^3 + 2*596392*a^2*c + 596392^2*a*c^2 - 596392*a*b^2 +
    3*177274290*a*b*c - 177274290*b^3 + 596392*177274290*b*c^2 + 177274290^2*c^3

abbrev Vec := ℤ × ℤ × ℤ

def times (x y : Vec) : Vec :=
  let (a,b,c) := x
  let (d,e,f) := y
  (a*d-177274290*c*e-177274290*b*f,
   b*d+(a+596392*c)*e+(596392*b-177274290*c)*f,
   c*d+b*e+(a+596392*c)*f)

def ev {K : Type} [CommRing K] (x : Vec) (t : K) : K :=
  (x.1:K)+(x.2.1:K)*t+(x.2.2:K)*t^2

theorem times_eval {K : Type} [CommRing K] {t : K} (ht : cubic t = 0)
    (x y : Vec) : ev (times x y) t = ev x t * ev y t := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  unfold cubic at ht
  simp only [ev,times]
  push_cast
  linear_combination -((b:K)*f+(c:K)*e+(c:K)*f*t)*ht

section Matrix
omit [Nontrivial R]
variable {S : Type} [CommRing S] [Algebra R S]
variable {t : S} (B : Basis (Fin 3) R S) (hb : ∀ i, B i = t ^ (i : ℕ))

include hb in
theorem repr_ev (x : Vec) (i : Fin 3) :
    B.repr (ev x t) i = ![(x.1:R),(x.2.1:R),(x.2.2:R)] i := by
  let v : Fin 3 → R := ![(x.1:R),(x.2.1:R),(x.2.2:R)]
  have hv : B.equivFun.symm v = ev x t := by
    simp [Basis.equivFun_symm_apply, Fin.sum_univ_succ, v, hb, ev,
      Algebra.smul_def, add_assoc]
  rw [← hv]
  exact congrFun (B.equivFun.apply_symm_apply v) i

def mat (a b c : ℤ) : Matrix (Fin 3) (Fin 3) R :=
  !![a, -177274290*c, -177274290*b;
     b, a+596392*c, 596392*b-177274290*c;
     c, b, a+596392*c]

include hb in
theorem left_matrix (ht : cubic t = 0) (a b c : ℤ) :
    Algebra.leftMulMatrix B (ev (a,b,c) t) = mat R a b c := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have h0 : B 0 = ev (1,0,0) t := by simp [hb,ev]
  have h1 : B 1 = ev (0,1,0) t := by simp [hb,ev]
  have h2 : B 2 = ev (0,0,1) t := by simp [hb,ev]
  fin_cases j
  · change B.repr (_ * B 0) i = mat R a b c i 0
    rw [h0,← times_eval ht,repr_ev R B hb]
    fin_cases i <;> simp [times,mat]
  · change B.repr (_ * B 1) i = mat R a b c i 1
    rw [h1,← times_eval ht,repr_ev R B hb]
    fin_cases i <;> simp [times,mat]
  · change B.repr (_ * B 2) i = mat R a b c i 2
    rw [h2,← times_eval ht,repr_ev R B hb]
    fin_cases i <;> simp [times,mat]

include hb in
theorem norm_of_basis (ht : cubic t = 0) (a b c : ℤ) :
    Algebra.norm R (ev (a,b,c) t) = (normForm a b c : R) := by
  rw [Algebra.norm_eq_matrix_det B, left_matrix R B hb ht, Matrix.det_fin_three]
  simp [mat,normForm]
  ring

end Matrix

theorem norm_det (a b c : ℤ) :
    Algebra.norm R (ev (a,b,c) (gen R)) = (normForm a b c : R) :=
  norm_of_basis R (powerBasis3 R) (powerBasis3_apply R) (gen_eq R) a b c

theorem field_norm (a b c : ℤ) :
    Algebra.norm ℚ (ev (a,b,c) (gen ℚ)) = (normForm a b c : ℚ) :=
  norm_det ℚ a b c

theorem gen_integral : IsIntegral ℤ (gen ℚ) :=
  ⟨poly ℤ, monic ℤ, (eval_cubic ℤ (gen ℚ)).trans (gen_eq ℚ)⟩

/-- The chosen root viewed as an algebraic integer. -/
def w : 𝓞 K := ⟨gen ℚ, gen_integral⟩

theorem map_cubic {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : A) :
    f (cubic t) = cubic (f t) := by
  simp [cubic, map_ofNat]

theorem map_ev {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Vec) (t : A) :
    f (ev x t) = ev x (f t) := by
  simp [ev]

theorem w_root : cubic w = 0 := by
  apply NumberField.RingOfIntegers.ext
  change algebraMap (𝓞 K) K (cubic w) = algebraMap (𝓞 K) K 0
  rw [map_cubic, map_zero]
  exact gen_eq ℚ

theorem minpoly_gen : minpoly ℚ (gen ℚ) = poly ℚ := by
  refine (AdjoinRoot.minpoly_root (monic ℚ).ne_zero).trans ?_
  rw [(monic ℚ).leadingCoeff, inv_one, C.map_one, mul_one]

theorem derivative_eval (x : K) :
    aeval x (poly ℚ).derivative = ev (-596392,0,3) x := by
  simp [poly, derivative_mul, ev, map_ofNat]
  ring

theorem derivative_norm :
    Algebra.norm ℚ (aeval (gen ℚ) (minpoly ℚ (gen ℚ)).derivative) = -284144762452 := by
  rw [minpoly_gen, derivative_eval, field_norm]
  norm_num [normForm]

theorem discr_power :
    Algebra.discr ℚ (AdjoinRoot.powerBasis' (monic ℚ)).basis = 284144762452 := by
  refine (Algebra.discr_powerBasis_eq_norm ℚ (AdjoinRoot.powerBasis' (monic ℚ))).trans ?_
  change (-1 : ℚ) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) *
    Algebra.norm ℚ (aeval (gen ℚ) (minpoly ℚ (gen ℚ)).derivative) = 284144762452
  rw [derivative_norm, finrank_three]
  norm_num

theorem discr_three : Algebra.discr ℚ (powerBasis3 ℚ) = 284144762452 := by
  rw [powerBasis3, Basis.coe_reindex, Algebra.discr_reindex, discr_power]

/-- Every member of the basis 1,t,t² is integral over ℤ. -/
theorem powers_integral (i : Fin 3) : IsIntegral ℤ (powerBasis3 ℚ i) := by
  rw [powerBasis3_apply]
  exact gen_integral.pow (i : ℕ)

open Matrix

/-- Cramer's rule with integral columns gives a common denominator. -/
theorem cramer_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (u : ι → ℚ) (hM : ∀ i j, IsIntegral ℤ (M i j))
    (hu : ∀ i, IsIntegral ℤ ((M *ᵥ u) i)) (i : ι) :
    IsIntegral ℤ (M.det * u i) := by
  have hc : M.cramer (M *ᵥ u) = M.det • u := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  change IsIntegral ℤ ((M.det • u) i)
  rw [← hc, cramer_apply]
  apply IsIntegral.det
  intro j k
  rw [updateCol_apply]
  split
  · exact hu j
  · exact hM j k

/-- Strengthen apullin's discriminant identity so the same determinant
also clears all coordinates of every integral element.
See https://wiki.lefttosolve.com/d/412108 for the original factor lemma. -/
theorem discr_and_coordinates (L : Type*) [Field L] [NumberField L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ L) (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ d : ℤ, Algebra.discr ℚ b = ((d ^ 2 * NumberField.discr L : ℤ) : ℚ) ∧
      ∀ (z : 𝓞 L) (i : ι), IsIntegral ℤ ((d : ℚ) * b.repr (z : L) i) := by
  let e := (NumberField.integralBasis L).reindex ((NumberField.integralBasis L).indexEquiv b)
  have he (z : 𝓞 L) (i : ι) : IsIntegral ℤ (e.repr (z : L) i) := by
    simp only [e, Basis.repr_reindex_apply]
    change IsIntegral ℤ ((NumberField.integralBasis L).repr
      (algebraMap (𝓞 L) L z) _)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hm (i j : ι) : IsIntegral ℤ (e.toMatrix b i j) := he ⟨b j, hb j⟩ i
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hm)
  refine ⟨d, ?_, ?_⟩
  · rw [← e.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul, ← hd]
    simp [e, NumberField.coe_discr, Algebra.discr_reindex]
  · intro z i
    change IsIntegral ℤ (algebraMap ℤ ℚ d * b.repr (z : L) i)
    rw [hd]
    apply cramer_integral (e.toMatrix b) (b.repr (z : L)) hm _ i
    rw [b.toMatrix_mulVec_repr e]
    exact he z

end MO239499.At337.Cubic

end
end

-- Basis337.lean
section

/-!
# MO 239499 · The full integral basis required by the filter at 337

Alienchisel, 30 December 2026. The denominator and Eisenstein steps
follow Places49. The coordinates for 337 use w = 1 - 2t + m. Both
directions of the integral change of basis are proved below.
-/

noncomputable section
namespace MO239499.At337.Cubic
open scoped NumberField
open Polynomial Module
open MO239499.At337.Local

theorem det_dvd_two {d : ℤ} (hd : d^2 ∣ 284144762452) : d ∣ 2 := by
  have h₂ : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hp : Prime (71036190613 : ℤ) := Int.prime_iff_natAbs_prime.mpr
    odd_prime
  have hc : IsCoprime (2 : ℤ) 71036190613 := ⟨-35518095306, 1, by norm_num⟩
  have hf := squarefree_mul_iff.mpr ⟨hc.isRelPrime, h₂.squarefree, hp.squarefree⟩
  apply hf.dvd_of_squarefree_of_mul_dvd_mul_right
  rw [← sq, show (2 * 71036190613 : ℤ) * 2 = 284144762452 by norm_num]
  exact hd

/-- Every coordinate of 2z in the power basis is an integer. -/
theorem twice_coordinate (z : 𝓞 K) (i : Fin 3) :
    ∃ a : ℤ, (powerBasis3 ℚ).repr (2 * (z : K)) i = (a : ℚ) := by
  obtain ⟨d, hd, hc⟩ := discr_and_coordinates K (powerBasis3 ℚ) powers_integral
  rw [discr_three] at hd
  have he : (284144762452 : ℤ) = d^2 * NumberField.discr K := by exact_mod_cast hd
  obtain ⟨k, hk⟩ := det_dvd_two (d := d) ⟨_, he⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hc z i)
  change (a : ℚ) = (d : ℚ) * (powerBasis3 ℚ).repr (z : K) i at ha
  have hk' : (2 : ℚ) = (k : ℚ) * (d : ℚ) := by
    rw [mul_comm]
    exact_mod_cast hk
  refine ⟨k * a, ?_⟩
  rw [two_mul, map_add, Finsupp.add_apply, ← two_mul, hk', mul_assoc, ← ha, Int.cast_mul]

/-- Explicit coefficients in the full ring of integers. -/
theorem twice_expand (z : 𝓞 K) :
    ∃ a b c : ℤ, 2 * z = (a : 𝓞 K) + b * w + c * w ^ 2 := by
  obtain ⟨a, ha⟩ := twice_coordinate z 0
  obtain ⟨b, hb⟩ := twice_coordinate z 1
  obtain ⟨c, hc⟩ := twice_coordinate z 2
  refine ⟨a, b, c, ?_⟩
  apply NumberField.RingOfIntegers.ext
  change algebraMap (𝓞 K) K (2 * z) = algebraMap (𝓞 K) K (ev (a,b,c) w)
  rw [map_mul, map_ofNat, map_ev]
  change 2 * (z : K) = ev (a,b,c) (gen ℚ)
  apply (powerBasis3 ℚ).ext_elem
  intro i
  rw [repr_ev ℚ (powerBasis3 ℚ) (powerBasis3_apply ℚ)]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The integer minimal polynomial of the field generator. -/
theorem minpoly_Z : minpoly ℤ (gen ℚ) = poly ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ gen_integral, minpoly_gen]
  simp [poly, map_ofNat]

/-- Eisenstein at two clears the possible factor of two in the index. -/
theorem mem_order (z : 𝓞 K) : (z : K) ∈ Algebra.adjoin ℤ ({gen ℚ} : Set K) := by
  have twice : (2 : ℤ) • (z : K) ∈ Algebra.adjoin ℤ ({gen ℚ} : Set K) := by
    obtain ⟨a,b,c,h⟩ := twice_expand z
    have he := congrArg (algebraMap (𝓞 K) K) h
    simp only [map_mul,map_add,map_ofNat,map_intCast,map_pow] at he
    rw [zsmul_eq_mul, Int.cast_ofNat]
    change 2 * algebraMap (𝓞 K) K z ∈ _
    rw [he]
    let S := Algebra.adjoin ℤ ({gen ℚ} : Set K)
    have ht : algebraMap (𝓞 K) K w ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
    exact S.add_mem (S.add_mem (S.intCast_mem a) (S.mul_mem (S.intCast_mem b) ht))
      (S.mul_mem (S.intCast_mem c) (S.pow_mem ht 2))
  have hei : (minpoly ℤ (gen ℚ)).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    rw [minpoly_Z]
    exact eisenstein
  exact mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt
    (B := AdjoinRoot.powerBasis' (monic ℚ)) (by norm_num : Prime (2 : ℤ))
    gen_integral z.property twice hei

/-- Every algebraic integer is a polynomial in w over the integers. -/
theorem adjoin_w : Algebra.adjoin ℤ ({w} : Set (𝓞 K)) = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  apply top_unique
  intro z _
  have hz := mem_order z
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p,hp⟩ := hz
  refine ⟨p, ?_⟩
  apply NumberField.RingOfIntegers.ext
  change algebraMap (𝓞 K) K (aeval w p) = algebraMap (𝓞 K) K z
  rw [← Polynomial.aeval_algebraMap_apply]
  exact hp

theorem integral_w : IsIntegral ℤ w :=
  ⟨poly ℤ, monic ℤ, (eval_cubic ℤ w).trans w_root⟩

theorem minpoly_w : minpoly ℤ w = poly ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K integral_w]
  change minpoly ℚ (gen ℚ) = _
  rw [minpoly_gen]
  simp [poly, map_ofNat]

/-- Identify the full ring of integers with the monic cubic's order. -/
def monicOrder := IsAdjoinRootMonic.mkOfAdjoinEqTop integral_w adjoin_w

theorem degree_int : (minpoly ℤ w).natDegree = 3 := by
  rw [minpoly_w, degree_three]

def intBasis : Basis (Fin 3) ℤ (𝓞 K) :=
  monicOrder.basis.reindex (finCongr degree_int)

theorem intBasis_apply (i : Fin 3) : intBasis i = w ^ (i:ℕ) := by
  have he : monicOrder.root = w := IsAdjoinRoot.mkOfAdjoinEqTop_root integral_w adjoin_w
  rw [intBasis, Basis.reindex_apply, IsAdjoinRootMonic.basis_apply, he]
  rfl

def coords (z : 𝓞 K) : Vec :=
  (intBasis.repr z 0, intBasis.repr z 1, intBasis.repr z 2)

theorem coords_ev (v : Vec) : coords (ev v w) = v := by
  unfold coords
  simp only [repr_ev ℤ intBasis intBasis_apply]
  rfl

theorem ev_coords (z : 𝓞 K) : ev (coords z) w = z := by
  apply intBasis.ext_elem
  intro i
  rw [repr_ev ℤ intBasis intBasis_apply]
  fin_cases i <;> rfl

def genT {R : Type*} [CommRing R] (u : R) : R := 397595 - 446*u - u^2
def genM {R : Type*} [CommRing R] (u : R) : R := 795189 - 891*u - 2*u^2

theorem generator_table {R : Type*} [CommRing R] {u : R} (hu : cubic u = 0) :
    Table (genT u) (genM u) := by
  unfold cubic at hu
  constructor <;> unfold genT genM
  · linear_combination (u+892) * hu
  · linear_combination (2*u+1783) * hu
  · linear_combination (4*u+3564) * hu

theorem generator_identities {R : Type*} [CommRing R] (u : R) :
    1 - 2*genT u + genM u = u ∧ theta (genT u) (genM u) = u^2 + 448*u - 398721 := by
  unfold genT genM theta
  constructor <;> ring

abbrev t := genT w
abbrev m := genM w

theorem table : Table t m := generator_table w_root

abbrev theta337 : 𝓞 K := theta t m

theorem theta337_eq : theta337 = w^2 + 448*w - 398721 :=
  (generator_identities w).2

theorem theta337_root : f theta337 = 0 := Local.root table

/-- Integer coordinates in the basis 1,t,m to coordinates in 1,w,w². -/
def toPowers (v : Vec) : Vec :=
  let (a,b,c) := v
  (a+397595*b+795189*c, -446*b-891*c, -b-2*c)

/-- In the reverse direction w = 1−2t+m and w² = 397149+891t−446m. -/
def fromPowers (v : Vec) : Vec :=
  let (a,b,c) := v
  (a+b+397149*c, -2*b+891*c, b-446*c)

theorem from_to (v : Vec) : fromPowers (toPowers v) = v := by
  rcases v with ⟨a,b,c⟩
  simp only [fromPowers, toPowers, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem to_from (v : Vec) : toPowers (fromPowers v) = v := by
  rcases v with ⟨a,b,c⟩
  simp only [fromPowers, toPowers, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem value_eq (v : Vec) : value t m v = ev (toPowers v) w := by
  rcases v with ⟨a,b,c⟩
  simp only [value, t, m, genT, genM, ev, toPowers]
  push_cast
  ring

/-- Extract the unique triple of integral coefficients of an algebraic integer. -/
def readBasis (z : 𝓞 K) : Vec := fromPowers (coords z)

theorem read_value (v : Vec) : readBasis (value t m v) = v := by
  rw [readBasis, value_eq, coords_ev, from_to]

theorem value_read (z : 𝓞 K) : value t m (readBasis z) = z := by
  rw [readBasis, value_eq, to_from, ev_coords]

/-- No assumptions on the order or the class group. -/
theorem basis337 : Basis3 t m :=
  ⟨table, (show Function.LeftInverse readBasis (value t m) from read_value).injective,
    (show Function.RightInverse readBasis (value t m) from value_read).surjective⟩

end MO239499.At337.Cubic

end
end

-- Places337.lean
section

/-!
# MO 239499 · The two places at 337

Alienchisel, 30 December 2026. On ordinarybob's R3 refined by 1-13rm0d.
The finite lift follows Places49. The real embedding comes from a sign
change of the smaller cubic in the coordinate t. Both use the integral
basis in Basis337. Only the pointwise cover is needed in addition to
the curve equation for the final two alternatives.
-/

noncomputable section
namespace MO239499.At337.Cubic
open scoped NumberField
open Polynomial
open MO239499.At337.Local

/-- Lift a residue of the power generator to the entire ring of integers. -/
def residue {S : Type} [CommRing S] (r : S) (hr : cubic r = 0) : 𝓞 K →+* S :=
  ((IsAdjoinRoot.mkOfAdjoinEqTop integral_w adjoin_w).liftHom r
    (by rw [minpoly_w, eval_cubic, hr])).toRingHom

theorem residue_w {S : Type} [CommRing S] (r : S) (hr : cubic r = 0) :
    residue r hr w = r := by
  let a := IsAdjoinRoot.mkOfAdjoinEqTop integral_w adjoin_w
  have e : a.root = w := IsAdjoinRoot.mkOfAdjoinEqTop_root integral_w adjoin_w
  have h : aeval r (minpoly ℤ w) = 0 := by rw [minpoly_w, eval_cubic, hr]
  change a.liftHom r h w = r
  exact (congrArg (a.liftHom r h) e.symm).trans (a.liftHom_root h)

theorem root_three : cubic (1 : ZMod 3) = 0 := by decide +kernel

def at3 : 𝓞 K →+* ZMod 3 := residue 1 root_three

theorem at3_w : at3 w = 1 := residue_w _ _

theorem at3_images : at3 t = 2 ∧ at3 m = 1 ∧ at3 theta337 = 2 := by
  rw [theta337_eq]
  simp only [t,m,genT,genM,map_add,map_sub,map_mul,map_pow,map_ofNat,at3_w]
  decide +kernel

/-- Use the t coordinate so the isolating interval has integer endpoints. -/
def reduced (x : ℝ) : ℝ := x^3 - x^2 - 50273*x + 4311525

theorem endpoints : reduced 119 = 36 ∧ reduced 120 = -7635 := by
  norm_num [reduced]

theorem interior_root : ∃ x : ℝ, x ∈ Set.Ioo (119:ℝ) 120 ∧ reduced x = 0 := by
  have hc : Continuous reduced := by
    unfold reduced
    fun_prop
  have hz : (0:ℝ) ∈ Set.Ioo (reduced 120) (reduced 119) := by
    rw [endpoints.1, endpoints.2]
    constructor <;> norm_num
  exact intermediate_value_Ioo' (by norm_num : (119:ℝ) ≤ 120) hc.continuousOn hz

/-- Invert t = genT w on the reduced cubic. -/
def recover (x : ℝ) : ℝ := (x^2 + 118*x - 33555) / 6

theorem recover_root {x : ℝ} (hx : reduced x = 0) : cubic (recover x) = 0 := by
  unfold reduced at hx
  unfold cubic recover
  linear_combination ((x^3 + 355*x^2 - 8265*x - 8586783) / 216) * hx

theorem recover_t {x : ℝ} (hx : reduced x = 0) : genT (recover x) = x := by
  unfold reduced at hx
  unfold genT recover
  linear_combination (-(x + 237) / 36) * hx

/-- A real root of the reduced polynomial specifies a map on the field. -/
theorem lift_condition {x : ℝ} (hx : reduced x = 0) :
    (poly ℚ).eval₂ (algebraMap ℚ ℝ) (recover x) = 0 := by
  rw [← Polynomial.aeval_def, eval_cubic, recover_root hx]

def realLift {x : ℝ} (hx : reduced x = 0) : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (recover x) (lift_condition hx)

theorem realLift_w {x : ℝ} (hx : reduced x = 0) :
    realLift hx (w : K) = recover x :=
  AdjoinRoot.lift_root (lift_condition hx)

theorem realLift_t {x : ℝ} (hx : reduced x = 0) : realLift hx (t : K) = x := by
  let φ := (realLift hx).comp (algebraMap (𝓞 K) K)
  have hw : φ w = recover x := realLift_w hx
  change φ (genT w) = x
  have he : φ (genT w) = genT (recover x) := by
    simp only [genT,map_sub,map_mul,map_pow,map_ofNat,hw]
  exact he.trans (recover_t hx)

theorem exists_real : ∃ σ : K →+* ℝ, 119 < σ (t : K) ∧ σ (t : K) < 120 := by
  obtain ⟨x,hx,he⟩ := interior_root
  refine ⟨realLift he, ?_⟩
  rw [realLift_t he]
  exact hx

/-- The residue and real maps requested by the local filter. -/
def places : Places t m where
  at3 := at3
  h3t := at3_images.1
  h3m := at3_images.2.1
  σ := Classical.choose exists_real
  lo := (Classical.choose_spec exists_real).1
  hi := (Classical.choose_spec exists_real).2

theorem real_injective : Function.Injective places.σ := places.σ.injective

/-- Every covered affine point has one of the two surviving square classes. -/
theorem two_of_covered {x y : ℚ} (h : y^2 = f x) (hc : Covered t m x) :
    IsSquare ((x : K) - (theta337 : K)) ∨
    IsSquare (((value t m known : 𝓞 K) : K) * ((x : K) - (theta337 : K))) :=
  Local.two_of_covered basis337 places h hc

end MO239499.At337.Cubic

end
end

-- Norm337.lean
section

/-!
# MO 239499 · Norm of the point difference at 337

Alienchisel, 30 December 2026, on ordinarybob's R3 refined by 1-13rm0d.
Adapt the point and quotient lemmas in Norm49 to the generator in
Basis337. The square-class convention follows xdaybreakerx at
https://wiki.lefttosolve.com/d/273701.

The norm identity has no requirement on the square-class cover.
-/

noncomputable section
namespace MO239499.At337.Norm
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic

theorem theta_coe : (theta337 : K) = (gen ℚ)^2 + 448*(gen ℚ) - 398721 := by
  change algebraMap (𝓞 K) K theta337 = _
  simp only [theta337_eq, map_add, map_sub, map_pow, map_mul, map_ofNat]
  rfl

theorem difference_coords (a b : ℤ) : (a : K) - (b : K) * (theta337 : K) =
    ev (a + 398721*b, -(448*b), -b) (gen ℚ) := by
  rw [theta_coe]
  simp only [ev, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  ring

/-- The homogeneous norm identity, including b = 0. -/
theorem norm_homogeneous (a b : ℤ) :
    Algebra.norm ℚ ((a : K) - (b : K) * (theta337 : K)) =
      ((a^3 + 3379*a^2*b + 1052451*a*b^2 - 27597267*b^3 : ℤ) : ℚ) := by
  rw [difference_coords, field_norm]
  apply congrArg (fun z : ℤ => (z : ℚ))
  unfold normForm
  ring

theorem clear_den (x : ℚ) :
    (x.den : K) * (algebraMap ℚ K x - (theta337 : K)) =
      (x.num : K) - ((x.den : ℤ) : K) * (theta337 : K) := by
  have hx := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num x)
  rw [map_mul, map_natCast, map_intCast] at hx
  rw [mul_sub, hx, Int.cast_natCast]

/-- The same field element as in Cubic.two_of_covered, for arbitrary rational x. -/
theorem norm_sub (x : ℚ) :
    Algebra.norm ℚ ((x : K) - (theta337 : K)) = f x := by
  change Algebra.norm ℚ (algebraMap ℚ K x - (theta337 : K)) = f x
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  have hn := congrArg (Algebra.norm ℚ) (clear_den x)
  rw [map_mul, Algebra.norm_natCast, finrank_three, norm_homogeneous] at hn
  rw [hn]
  push_cast
  rw [← Rat.den_mul_eq_num x]
  unfold f
  ring

/-- No restriction on the numerator or denominator of the point. -/
theorem point_norm {x y : ℚ} (hc : y^2 = f x) :
    Algebra.norm ℚ ((x : K) - (theta337 : K)) = y^2 ∧ y^2 ≠ 0 :=
  ⟨(norm_sub x).trans hc.symm, fun h => no_root x (hc.symm.trans h)⟩

theorem nonzero_point_norm {x y : ℚ} (hc : y^2 = f x) :
    IsSquare (Algebra.norm ℚ ((x : K) - (theta337 : K))) ∧
      Algebra.norm ℚ ((x : K) - (theta337 : K)) ≠ 0 := by
  rw [(point_norm hc).1]
  exact ⟨(isSquare_iff_exists_sq _).mpr ⟨y,rfl⟩, (point_norm hc).2⟩

abbrev Classes := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

def classOf (u : Kˣ) : Classes := QuotientGroup.mk u

/-- A quotient comparison in the multiplicative group of the field. -/
theorem class_eq_iff (a b : Kˣ) : classOf a = classOf b ↔ IsSquare (a * b) := by
  unfold classOf
  rw [QuotientGroup.eq, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨c,hc⟩
    rw [powMonoidHom_apply] at hc
    refine ⟨a * c, ?_⟩
    rw [mul_pow, hc, pow_two, mul_assoc, ← mul_assoc a (a⁻¹) b, mul_inv_cancel, one_mul]
  · rintro ⟨c,hc⟩
    refine ⟨a⁻¹ * c, ?_⟩
    rw [powMonoidHom_apply, mul_pow, ← hc, pow_two, mul_assoc, ← mul_assoc a⁻¹ a b,
      inv_mul_cancel, one_mul]

theorem class_eq_iff_field (a b : Kˣ) :
    classOf a = classOf b ↔ IsSquare ((a : K) * (b : K)) := by
  rw [class_eq_iff, ← Units.val_mul]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨(c : K), congrArg Units.val hc⟩
  · rintro ⟨c,hc⟩
    have hn : c ≠ 0 := by
      intro h
      rw [h,zero_mul] at hc
      exact (a*b).ne_zero hc
    exact ⟨Units.mk0 c hn, Units.ext hc⟩

/-- Multiplying a representative by a field square preserves the norm condition. -/
theorem transfer {u v : Kˣ} (h : classOf u = classOf v)
    (hs : IsSquare (Algebra.norm ℚ (u : K))) :
    IsSquare (Algebra.norm ℚ (v : K)) := by
  unfold classOf at h
  obtain ⟨r,hr⟩ := QuotientGroup.eq.mp h
  rw [powMonoidHom_apply] at hr
  have he : v = u * r^2 := by rw [hr, mul_inv_cancel_left]
  rw [he, pow_two, Units.val_mul, Units.val_mul, map_mul, map_mul]
  exact hs.mul (IsSquare.mul_self _)

/-- A condition on classes, stated for every representative. -/
def squareNorm : Set Classes :=
  {c | ∀ u : Kˣ, classOf u = c → IsSquare (Algebra.norm ℚ (u : K))}

theorem mem_squareNorm (u : Kˣ) :
    classOf u ∈ squareNorm ↔ IsSquare (Algebra.norm ℚ (u : K)) :=
  ⟨fun h => h u rfl, fun hs _ he => transfer he.symm hs⟩

def pointClass (x : ℚ) : Classes :=
  classOf (Units.mk0 ((x : K) - (theta337 : K))
    (sub_ne_zero.mpr (ne_theta table x)))

theorem point_mem {x y : ℚ} (hc : y^2 = f x) : pointClass x ∈ squareNorm := by
  unfold pointClass
  apply (mem_squareNorm _).mpr
  exact (isSquare_iff_exists_sq _).mpr ⟨y, (point_norm hc).1⟩

end MO239499.At337.Norm

end
end

-- Integral337.lean
section

/-!
# MO 239499 · Integral representatives at 337

Alienchisel, 30 December 2026, on ordinarybob's R3 refined by 1-13rm0d.
Reuse the denominator and integral ideal argument from Integral49, with
the Norm337 field norm and the basis at 337.

For each affine point we prove a signed norm identity, coprimality and
equality of square classes. The last equivalence lets the existing local
filter use a cover of integral representatives. No cover is assumed in
the reduction or proved for all points.
-/

noncomputable section
namespace MO239499.At337.Integral
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Norm

/-- The numerator of a monic cubic after multiplying through by b³. -/
def form (A B C a b : ℤ) : ℤ :=
  a^3 + A*a^2*b + B*a*b^2 + C*b^3

/-- The numerator is a³ modulo b. -/
theorem form_coprime (A B C : ℤ) {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime (form A B C a b) b := by
  have h3 : IsCoprime (a^3) b := h.pow_left
  have e : form A B C a b = a^3 + b*(A*a^2 + B*a*b + C*b^2) := by
    unfold form
    ring
  rw [e]
  exact h3.add_mul_left_left _

/-- A monic cubic with integer coefficients has no denominator cancellation. -/
theorem cubic_reduced (A B C : ℤ) {x z : ℚ}
    (hz : z = x^3 + A*x^2 + B*x + C) :
    z.num = form A B C x.num x.den ∧ z.den = x.den^3 := by
  have hb : 0 < (x.den : ℤ)^3 := pow_pos (by exact_mod_cast x.den_pos) _
  have hc : IsCoprime (form A B C x.num x.den) ((x.den : ℤ)^3) :=
    (form_coprime A B C x.isCoprime_num_den).pow_right
  have hred := Int.isCoprime_iff_nat_coprime.mp hc
  have he : z = (form A B C x.num x.den : ℚ) / (((x.den : ℤ)^3 : ℤ) : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast hb.ne')).mpr
    rw [hz]
    unfold form
    push_cast
    rw [← Rat.mul_den_eq_num x]
    ring
  rw [he]
  refine ⟨Rat.num_div_eq_of_coprime hb hred, ?_⟩
  have hd := Rat.den_div_eq_of_coprime hb hred
  exact_mod_cast hd

/-- Evaluating the monic cubic in lowest terms identifies both denominators. -/
theorem point_reduced {x y : ℚ} (h : y^2 = f x) :
    y.num^2 = x.num^3 + 3379*x.num^2*x.den + 1052451*x.num*(x.den : ℤ)^2 -
      27597267*(x.den : ℤ)^3 ∧ y.den^2 = x.den^3 := by
  have hc := cubic_reduced 3379 1052451 (-27597267) (x := x) (z := y^2)
    (by simpa [f, sub_eq_add_neg] using h)
  simpa [form, sub_eq_add_neg] using hc

theorem denominators {x y : ℚ} (h : y^2 = f x) :
    ∃ c : ℕ, 0 < c ∧ x.den = c^2 ∧ y.den = c^3 := by
  obtain ⟨c, hx, hy⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
    (show Nat.Coprime 3 2 by decide) (point_reduced h).2.symm
  refine ⟨c, Nat.pos_of_ne_zero ?_, hx, hy⟩
  intro hc
  apply x.den_ne_zero
  simp [hx, hc]

theorem coordinate {q : ℚ} {c n : ℕ} (hn : 0 < n) (h : q.den = c^n) :
    q = (q.num : ℚ) / (c : ℚ)^n ∧ IsCoprime q.num (c : ℤ) := by
  have hd : IsCoprime q.num (q.den : ℤ) := q.isCoprime_num_den
  rw [h, Nat.cast_pow] at hd
  refine ⟨?_, (IsCoprime.pow_right_iff hn).mp hd⟩
  rw [← Nat.cast_pow, ← h]
  exact q.num_div_den.symm

/-- For x = a/b in lowest terms this is a − bθ in the full integer ring. -/
def alpha (x : ℚ) : 𝓞 K :=
  (x.num : 𝓞 K) - (x.den : 𝓞 K) * theta337

theorem coe_alpha (x : ℚ) :
    (alpha x : K) = (x.num : K) - ((x.den : ℤ) : K) * (theta337 : K) := by
  change algebraMap (𝓞 K) K (alpha x) = (x.num : K) -
    ((x.den : ℤ) : K) * algebraMap (𝓞 K) K theta337
  simp only [alpha, map_sub, map_intCast, map_natCast, map_mul, Int.cast_natCast]

/-- Clearing the denominator in the same field expression used by pointClass. -/
theorem alpha_mul (x : ℚ) :
    (alpha x : K) = (x.den : K) * ((x : K) - (theta337 : K)) := by
  rw [coe_alpha]
  exact (clear_den x).symm

theorem coe_alpha_ne_zero (x : ℚ) : (alpha x : K) ≠ 0 := by
  rw [alpha_mul]
  exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (sub_ne_zero.mpr (ne_theta table x))

theorem alpha_ne_zero (x : ℚ) : alpha x ≠ 0 := by
  intro h
  apply coe_alpha_ne_zero x
  rw [h]
  rfl

/-- Map the integer Bézout identity to O_K and subtract a multiple of b. -/
theorem coprime_den (x : ℚ) : IsCoprime (alpha x) (x.den : 𝓞 K) := by
  rw [alpha, IsCoprime.sub_mul_left_left_iff]
  simpa only [Int.cast_natCast] using (x.isCoprime_num_den.intCast (R := 𝓞 K))

theorem coprime_c {x : ℚ} {c : ℕ} (hc : x.den = c^2) :
    IsCoprime (alpha x) (c : 𝓞 K) := by
  have h := coprime_den x
  rw [hc, Nat.cast_pow] at h
  exact (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp h

theorem divide_by_square {x : ℚ} {c : ℕ} (hc : x.den = c^2) :
    (x : K) - (theta337 : K) = (alpha x : K) / (c : K)^2 := by
  have hd : (x.den : K) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [← Nat.cast_pow, ← hc]
  apply (eq_div_iff hd).mpr
  rw [mul_comm, alpha_mul]

/-- The signed norm of the numerator in the full ring of integers. -/
theorem norm_alpha {x y : ℚ} (h : y^2 = f x) :
    Algebra.norm ℤ (alpha x) = y.num^2 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, coe_alpha, norm_homogeneous, (point_reduced h).1]

theorem norm_ne_zero (x : ℚ) : Algebra.norm ℤ (alpha x) ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr (alpha_ne_zero x)

theorem span_norm {x y : ℚ} (h : y^2 = f x) :
    Ideal.absNorm (Ideal.span {alpha x}) = y.num.natAbs^2 := by
  rw [Ideal.absNorm_span_singleton, norm_alpha h, Int.natAbs_pow]

def alphaClass (x : ℚ) : Classes :=
  classOf (Units.mk0 (alpha x : K) (coe_alpha_ne_zero x))

/-- The two representatives have product (c · (x − θ))². -/
theorem same_class {x : ℚ} {c : ℕ} (hc : x.den = c^2) :
    alphaClass x = pointClass x := by
  unfold alphaClass pointClass
  apply (class_eq_iff_field _ _).mpr
  change IsSquare ((alpha x : K) * ((x : K) - (theta337 : K)))
  refine ⟨(c : K) * ((x : K) - (theta337 : K)), ?_⟩
  rw [alpha_mul, hc, Nat.cast_pow]
  ring

/-- Use the reduced signed numerators of x and y. -/
structure IntegralPoint (x y : ℚ) (c : ℕ) : Prop where
  positive : 0 < c
  denX : x.den = c^2
  denY : y.den = c^3
  coordX : x = (x.num : ℚ) / (c : ℚ)^2
  coordY : y = (y.num : ℚ) / (c : ℚ)^3
  coprimeX : IsCoprime x.num (c : ℤ)
  coprimeY : IsCoprime y.num (c : ℤ)
  numerator : alpha x = (x.num : 𝓞 K) - (c : 𝓞 K)^2 * theta337
  nonzero : alpha x ≠ 0
  coprime : IsCoprime (alpha x) (c : 𝓞 K)
  signedNorm : Algebra.norm ℤ (alpha x) = y.num^2
  normNonzero : y.num^2 ≠ 0
  idealNorm : Ideal.absNorm (Ideal.span {alpha x}) = y.num.natAbs^2
  quotient : (x : K) - (theta337 : K) = (alpha x : K) / (c : K)^2
  classEq : alphaClass x = pointClass x

/-- Every rational affine point has an integral representative in its descent class. -/
theorem integral_reduction {x y : ℚ} (h : y^2 = f x) :
    ∃ c : ℕ, IntegralPoint x y c := by
  obtain ⟨c, hc, hx, hy⟩ := denominators h
  obtain ⟨ex, hxc⟩ := coordinate (by decide : 0 < 2) hx
  obtain ⟨ey, hyc⟩ := coordinate (by decide : 0 < 3) hy
  refine ⟨c, hc, hx, hy, ex, ey, hxc, hyc, ?_, alpha_ne_zero x, coprime_c hx,
    norm_alpha h, ?_, span_norm h, divide_by_square hx, same_class hx⟩
  · rw [alpha, hx, Nat.cast_pow]
  · rw [← norm_alpha h]
    exact norm_ne_zero x

/-- Multiplying either representative by the same test factor gives
equivalent square tests, even when the factor is zero. -/
theorem test_iff {x y : ℚ} (h : y^2 = f x) (u : K) :
    IsSquare (u * (alpha x : K)) ↔ IsSquare (u * ((x : K) - (theta337 : K))) := by
  obtain ⟨c,hc,hx,_⟩ := denominators h
  have hn : (c : K) ≠ 0 := by exact_mod_cast hc.ne'
  rw [alpha_mul, hx, Nat.cast_pow, mul_left_comm, pow_two]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v / (c:K), ?_⟩
    rw [div_mul_div_comm]
    apply (eq_div_iff (mul_ne_zero hn hn)).mpr
    rw [mul_comm]
    exact hv
  · exact fun hs => (IsSquare.mul_self _).mul hs

/-- This is the remaining pointwise cover, expressed on the numerator. -/
def IntegralCovered (x : ℚ) : Prop :=
  ∃ i j k l : Bool, IsSquare (((value t m (weight i j k l) : 𝓞 K) : K) * (alpha x : K))

theorem cover_iff {x y : ℚ} (h : y^2 = f x) :
    IntegralCovered x ↔ Covered t m x := by
  simp only [IntegralCovered, Covered, test_iff h]

theorem two_of_integral_cover {x y : ℚ} (h : y^2 = f x) (hc : IntegralCovered x) :
    IsSquare ((x : K) - (theta337 : K)) ∨
    IsSquare (((value t m known : 𝓞 K) : K) * ((x : K) - (theta337 : K))) :=
  MO239499.At337.Cubic.two_of_covered h ((cover_iff h).mp hc)

end MO239499.At337.Integral

end
end

-- NormPower13.lean
section

/-!
# Prime powers in a numerator ideal and its absolute norm

Local work for MO 239499, on ordinarybob's R3 as refined by 1-13rm0d.
Compare sonyafarmer54-art's general norm formula OMA.discfact_ideal
(LTS Wiki 273031). Here only one prime over p can divide I.
We can use this directly on every divisor of I.
-/

namespace MO239499.At337.Power

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]
variable {I P : Ideal S} {p : ℕ}

/-- Every factor of I whose norm is divisible by p is divisible by P. -/
theorem dvd_of_dvd_absNorm_of_factor (hp : p.Prime)
    (hu : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) S, Q ∣ I → Q = P)
    {J : Ideal S} (hj : J ∣ I) (hd : p ∣ Ideal.absNorm J) : P ∣ J := by
  obtain ⟨Q, hm, he, hQ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hd
  have hover : Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) S := ⟨hm.isPrime, ⟨he.symm⟩⟩
  rw [← hu Q hover (dvd_trans hQ hj)]
  exact hQ

/-- If P has norm p and is the only possible divisor of I over p, the two
prime-power divisibility tests agree for all k. -/
theorem pow_dvd_iff (hp : p.Prime) (hn : Ideal.absNorm P = p)
    (hu : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) S, Q ∣ I → Q = P)
    (k : ℕ) : P ^ k ∣ I ↔ p ^ k ∣ Ideal.absNorm I := by
  constructor
  · rintro ⟨J, rfl⟩
    rw [map_mul, map_pow, hn]
    exact dvd_mul_right _ _
  · induction k with
    | zero => simp
    | succ k ih =>
      intro h
      have hk : p ^ k ∣ Ideal.absNorm I := (pow_dvd_pow p (Nat.le_succ k)).trans h
      obtain ⟨J, hJ⟩ := ih hk
      have hd : p ∣ Ideal.absNorm J := by
        rw [hJ, map_mul, map_pow, hn, pow_succ] at h
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos k) h
      have hj : J ∣ I := by
        rw [hJ]
        exact dvd_mul_left _ _
      have hP := dvd_of_dvd_absNorm_of_factor hp hu hj hd
      rw [hJ, pow_succ]
      exact mul_dvd_mul_left _ hP

end MO239499.At337.Power

end

-- Regular337.lean
section

/-!
# MO 239499 · Prime divisors of the integral representative for (1,337)

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel's Regular49 argument to the full integer ring of Basis337.
See also koolkao (Erdős 975, LTS 2250042) and Ethan (Erdős 976(i), LTS
2476165) for the quotient cardinality argument.

The congruence uses only the reduced fraction for x. No curve equation
or square-norm hypothesis is needed for the uniqueness and norm claims.
-/

noncomputable section
namespace MO239499.At337.Regular
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral

/-- Rational primes excluded by the residue calculation. -/
def exceptions : Finset ℕ := {2, 3, 337}

variable {F : Type} [Field F] {x : ℚ}

/-- A polynomial identity for every root of the generator cubic. -/
theorem root_relation {R : Type*} [CommRing R] {z : R} (hz : cubic z = 0) :
    (z^2 + 448*z - 398721 + 3033) * (448 - z) = (6066 : R) := by
  unfold cubic at hz
  linear_combination -hz

/-- The identity in the full ring of integers, for the actual θ and w. -/
theorem theta_relation : (theta337 + 3033) * (448 - w) = 6066 := by
  rw [theta337_eq]
  exact root_relation w_root

/-- The residue of the generator is forced even over a larger residue field. -/
theorem regular {a d z : F} (hn : (6066 : F) ≠ 0) (hd : d ≠ 0)
    (ha : a = d * (z^2 + 448*z - 398721)) (hz : cubic z = 0) :
    a + 3033*d ≠ 0 ∧ z = 448 - 6066*d / (a + 3033*d) := by
  have he : (a + 3033*d) * (448 - z) = 6066*d := by
    rw [ha]
    linear_combination d * root_relation hz
  have hne : a + 3033*d ≠ 0 := left_ne_zero_of_mul (by
    rw [he]
    exact mul_ne_zero hn hd : (a + 3033*d) * (448 - z) ≠ 0)
  have hq : 448 - z = 6066*d / (a + 3033*d) :=
    (eq_div_iff hne).mpr ((mul_comm _ _).trans he)
  exact ⟨hne, by rw [← hq, sub_sub_cancel]⟩

/-- The numerator and denominator cannot vanish together in a residue field. -/
theorem image_data (φ : 𝓞 K →+* F) (hα : φ (alpha x) = 0) :
    (x.den : F) ≠ 0 ∧
      (x.num : F) = (x.den : F) * ((φ w)^2 + 448*φ w - 398721) ∧ cubic (φ w) = 0 := by
  have hc := (coprime_den x).map φ
  rw [hα, map_natCast] at hc
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he] at hc
    exact not_isCoprime_zero_zero hc
  · rw [alpha, map_sub, map_intCast, map_mul, map_natCast, sub_eq_zero] at hα
    simpa only [theta337_eq, map_add, map_sub, map_pow, map_mul, map_ofNat] using hα
  · rw [← map_cubic, w_root, map_zero]

variable {p : ℕ}

/-- Factorization of the constant in the root relation. -/
theorem constant_ne_zero (F : Type) [Field F] [CharP F p] (hp : p ∉ exceptions) :
    (6066 : F) ≠ 0 := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨h2, h3, h337⟩ := hp
  have h2F : (2 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F (by decide : Nat.Prime 2) h2
  have h3F : (3 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F (by decide : Nat.Prime 3) h3
  have h337F : (337 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F (by norm_num : Nat.Prime 337) h337
  rw [show (6066 : F) = 2*3^2*337 by norm_num]
  exact mul_ne_zero (mul_ne_zero h2F (pow_ne_zero 2 h3F)) h337F

/-- The denominator is nonzero whenever there is such a divisor above p. -/
def value (p : ℕ) [Fact p.Prime] (x : ℚ) : ZMod p :=
  448 - 6066 * (x.den : ZMod p) / ((x.num : ZMod p) + 3033 * x.den)

section ResidueField
variable [Fact p.Prime]

/-- This value is independent of the choice of residue field. -/
theorem image_w [CharP F p] (hp : p ∉ exceptions) (φ : 𝓞 K →+* F)
    (hα : φ (alpha x) = 0) :
    (x.num : F) + 3033 * x.den ≠ 0 ∧
    φ w = ZMod.castHom (dvd_refl p) F (value p x) := by
  obtain ⟨hd, ha, ht⟩ := image_data φ hα
  simp only [value, map_sub, map_div₀, map_mul, map_add, map_natCast, map_intCast, map_ofNat]
  exact regular (constant_ne_zero F hp) hd ha ht

/-- A congruence with a common representative, independent of the quotient field. -/
theorem residue_iff (hp : p ∉ exceptions) {P : Ideal (𝓞 K)} [hP : P.IsPrime]
    (hpP : (p : 𝓞 K) ∈ P) (hα : alpha x ∈ P) (r : ZMod p) :
    w - (r.val : 𝓞 K) ∈ P ↔ r = value p x := by
  have hn : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hα
    exact alpha_ne_zero x hα
  have : P.IsMaximal := hP.isMaximal hn
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 K ⧸ P) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  obtain ⟨_, he⟩ := image_w hp (Ideal.Quotient.mk P) (Ideal.Quotient.eq_zero_iff_mem.mpr hα)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, sub_eq_zero, he]
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)), ZMod.natCast_zmod_val,
    (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)).injective.eq_iff, eq_comm]

/-- The formulation for a prime ideal above p dividing the principal ideal (α). -/
theorem prime_divisor_iff (hp : p ∉ exceptions) {P : Ideal (𝓞 K)}
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdiv : P ∣ Ideal.span {alpha x}) (r : ZMod p) :
    w - (r.val : 𝓞 K) ∈ P ↔ r = value p x := by
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hm := (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  have hα := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hdiv)
  exact residue_iff hp (by simpa using hm) hα r

end ResidueField

variable {r : ℕ} {I P Q : Ideal (𝓞 K)}

/-- Since the full integer ring is ℤ[w], every residue is represented by an integer
whenever w has an integer representative. This also works in characteristic two. -/
theorem congr_int (ht : w - (r : 𝓞 K) ∈ I) (z : 𝓞 K) :
    ∃ n : ℤ, z - (n : 𝓞 K) ∈ I := by
  have hz : z ∈ Algebra.adjoin ℤ ({w} : Set (𝓞 K)) := by
    rw [adjoin_w]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = w := Set.mem_singleton_iff.mp hy
    exact ⟨(r : ℤ), by simpa only [Int.cast_natCast] using ht⟩
  | algebraMap n =>
    refine ⟨n, ?_⟩
    simp
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    refine ⟨a + b, ?_⟩
    rw [Int.cast_add, add_sub_add_comm]
    exact I.add_mem ha hb
  | mul u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    refine ⟨a * b, ?_⟩
    have h := I.add_mem (I.mul_mem_left u hb) (I.mul_mem_left (b : 𝓞 K) ha)
    convert h using 1
    push_cast
    ring

/-- Any ideal over (p) containing w − r is generated by p and w − r. -/
theorem eq_span_of_residue [P.LiesOver (Ideal.span {(p : ℤ)})]
    (ht : w - (r : 𝓞 K) ∈ P) :
    P = Ideal.span {(p : 𝓞 K), w - (r : 𝓞 K)} := by
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), w - (r : 𝓞 K)}
  have hpP : (p : 𝓞 K) ∈ P := by
    have hm := (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa using hm
  have hle : J ≤ P := Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hpP, ht⟩)
  have hpJ : (p : 𝓞 K) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have htJ : w - (r : 𝓞 K) ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine le_antisymm ?_ hle
  intro z hz
  obtain ⟨n, hn⟩ := congr_int htJ z
  have hnP := P.sub_mem hz (hle hn)
  rw [sub_sub_cancel] at hnP
  have hnZ := (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) n).mpr (by simpa using hnP)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hnZ
  have hnJ : (n : 𝓞 K) ∈ J := by
    rw [hk, Int.cast_mul, Int.cast_natCast]
    exact J.mul_mem_right _ hpJ
  simpa only [sub_add_cancel] using J.add_mem hn hnJ

/-- Every residue class is the image of a rational integer. -/
theorem surjective_int
    (ht : w - (r : 𝓞 K) ∈ P) :
    Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap ℤ (𝓞 K))) := by
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨n, hn⟩ := congr_int ht z
  exact ⟨n, (Ideal.Quotient.eq.mpr hn).symm⟩

/-- Contraction to ℤ identifies the kernel of the same map. -/
theorem ker_int [P.LiesOver (Ideal.span {(p : ℤ)})] :
    RingHom.ker ((Ideal.Quotient.mk P).comp (algebraMap ℤ (𝓞 K))) =
      Ideal.span {(p : ℤ)} := by
  ext n
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) n).symm

/-- The quotient is ℤ/pℤ for every modulus with this contraction and residue. -/
def quotientEquiv [P.LiesOver (Ideal.span {(p : ℤ)})]
    (ht : w - (r : 𝓞 K) ∈ P) :
    (𝓞 K ⧸ P) ≃+* ZMod p := by
  let e := RingHom.quotientKerEquivOfSurjective (surjective_int ht)
  exact e.symm.trans ((Ideal.quotEquivOfEq (ker_int (P := P) (p := p))).trans
    (Int.quotientSpanNatEquivZMod p))

/-- Count the residue classes, without requiring P to be prime. -/
theorem absNorm_of_residue [P.LiesOver (Ideal.span {(p : ℤ)})]
    (ht : w - (r : 𝓞 K) ∈ P) : Ideal.absNorm P = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (quotientEquiv (p := p) ht).toEquiv, Nat.card_zmod]

/-- The same two generators work for every prime divisor over this p. -/
theorem prime_divisor_eq [Fact p.Prime] (hp : p ∉ exceptions)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdiv : P ∣ Ideal.span {alpha x}) :
    P = Ideal.span {(p : 𝓞 K), w - ((value p x).val : 𝓞 K)} := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  apply eq_span_of_residue
  exact (prime_divisor_iff hp hP hdiv (value p x)).mpr rfl

/-- For fixed x and p outside the three exceptions, at most one prime above p divides (α). -/
theorem prime_divisor_unique [Fact p.Prime] (hp : p ∉ exceptions)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hQ : Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdivP : P ∣ Ideal.span {alpha x}) (hdivQ : Q ∣ Ideal.span {alpha x}) :
    P = Q :=
  (prime_divisor_eq hp hP hdivP).trans (prime_divisor_eq hp hQ hdivQ).symm

/-- Outside the three exceptions every prime divisor of (α) above p has norm p. -/
theorem prime_divisor_absNorm {x : ℚ} [Fact p.Prime] (hp : p ∉ exceptions)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdiv : P ∣ Ideal.span {alpha x}) : Ideal.absNorm P = p := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have ht := (prime_divisor_iff hp hP hdiv (value p x)).mpr rfl
  exact absNorm_of_residue ht

/-- The norm and uniqueness assertions concern divisors of (α) over this p.
No existence of a divisor over an arbitrary p is asserted. -/
theorem regular_prime [Fact p.Prime] (hp : p ∉ exceptions)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdiv : P ∣ Ideal.span {alpha x}) :
    Ideal.absNorm P = p ∧
    ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      Q ∣ Ideal.span {alpha x} → Q = P := by
  exact ⟨prime_divisor_absNorm hp hP hdiv,
    fun _ hQ hd => prime_divisor_unique hp hQ hP hd hdiv⟩

end MO239499.At337.Regular

end
end

-- Parity337.lean
section

/-!
# MO 239499 · Even multiplicity away from 2, 3 and 337 at (1,337)

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Reuse NormPower13 verbatim. Adapt Alienchisel's Parity49 proof using
the ideal norm from Integral337 and prime divisor theorem from Regular337.

The exact formula applies to divisors. The parity statements also cover
prime ideals which do not divide the integral numerator ideal.
-/

namespace MO239499.At337.Parity
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic
open MO239499.At337.Integral MO239499.At337.Regular

variable {p : ℕ} [Fact p.Prime] {P : Ideal (𝓞 K)} {x y : ℚ}

/-- Every power is detected by the integer norm when the only possible
prime divisor over p is P and its norm is p. -/
theorem point_pow_dvd_iff (hcurve : y^2 = f x) (hn : Ideal.absNorm P = p)
    (hu : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      Q ∣ Ideal.span {alpha x} → Q = P) (k : ℕ) :
    P ^ k ∣ Ideal.span {alpha x} ↔ p ^ k ∣ y.num.natAbs ^ 2 := by
  rw [MO239499.At337.Power.pow_dvd_iff (Fact.out : p.Prime) hn hu k, span_norm hcurve]

/-- At a point, the norm is the nonzero square of the numerator of y. -/
theorem pow_dvd_iff_le (hcurve : y^2 = f x) (hn : Ideal.absNorm P = p)
    (hu : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      Q ∣ Ideal.span {alpha x} → Q = P) (k : ℕ) :
    P ^ k ∣ Ideal.span {alpha x} ↔ k ≤ 2 * y.num.natAbs.factorization p := by
  have hne : y.num.natAbs ^ 2 ≠ 0 := by
    rw [← Int.natAbs_pow, ← norm_alpha hcurve]
    exact Int.natAbs_ne_zero.mpr (norm_ne_zero x)
  rw [point_pow_dvd_iff hcurve hn hu,
    (Fact.out : p.Prime).pow_dvd_iff_le_factorization hne,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- This form can also be used when the norm and uniqueness are proved separately. -/
theorem multiplicity_of_unique (hcurve : y^2 = f x) (hn : Ideal.absNorm P = p)
    (hu : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      Q ∣ Ideal.span {alpha x} → Q = P) :
    multiplicity P (Ideal.span {alpha x}) = 2 * y.num.natAbs.factorization p := by
  have h := pow_dvd_iff_le hcurve hn hu
  exact multiplicity_eq_of_dvd_of_not_dvd ((h _).mpr le_rfl)
    (fun hnext => Nat.not_succ_le_self _ ((h _).mp hnext))

/-- Exact multiplicity for any divisor over p outside {2,3,337}. -/
theorem multiplicity_of_dvd (hp : p ∉ exceptions) (hcurve : y^2 = f x)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hd : P ∣ Ideal.span {alpha x}) :
    multiplicity P (Ideal.span {alpha x}) = 2 * y.num.natAbs.factorization p := by
  obtain ⟨hn, hu⟩ := regular_prime hp hP hd
  exact multiplicity_of_unique hcurve hn hu

/-- All primes over an allowed p have even multiplicity, including nondivisors. -/
theorem even_of_over (hp : p ∉ exceptions) (hcurve : y^2 = f x)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) :
    Even (multiplicity P (Ideal.span {alpha x})) := by
  by_cases hd : P ∣ Ideal.span {alpha x}
  · rw [multiplicity_of_dvd hp hcurve hP hd, two_mul]
    exact ⟨_, rfl⟩
  · rw [multiplicity_eq_zero.mpr hd]
    exact ⟨0, rfl⟩

/-- Any prime ideal of odd multiplicity lies above one of the three exceptions. -/
theorem odd_support (hcurve : y^2 = f x) (hP : P.IsPrime)
    (hodd : ¬ Even (multiplicity P (Ideal.span {alpha x}))) :
    ∃ q ∈ exceptions, P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K) := by
  have hd : P ∣ Ideal.span {alpha x} := by
    by_contra h
    apply hodd
    rw [multiplicity_eq_zero.mpr h]
    exact ⟨0, rfl⟩
  have h0 : Ideal.span {alpha x} ≠ (0 : Ideal (𝓞 K)) := by
    simpa using alpha_ne_zero x
  let : NeZero P := ⟨ne_zero_of_dvd_ne_zero h0 hd⟩
  let q := Ideal.absNorm (P.under ℤ)
  let : Fact q.Prime := ⟨Nat.absNorm_under_prime P⟩
  have hover : P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K) :=
    ⟨hP, Int.liesOver_span_absNorm P⟩
  refine ⟨q, ?_, hover⟩
  by_contra hq
  exact hodd (even_of_over hq hcurve hover)

/-- Intrinsic parity test, without specifying the rational prime below P. -/
theorem even_away (hcurve : y^2 = f x) (hP : P.IsPrime)
    (haway : ∀ q ∈ exceptions, (q : 𝓞 K) ∉ P) :
    Even (multiplicity P (Ideal.span {alpha x})) := by
  by_contra h
  obtain ⟨q, hq, hover⟩ := odd_support hcurve hP h
  have : P.LiesOver (Ideal.span {(q : ℤ)}) := hover.2
  have hm := (Ideal.mem_of_liesOver P (Ideal.span {(q : ℤ)}) (q : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  exact haway q hq (by simpa using hm)

/-- A direct version with all three exceptional rational primes explicit. -/
theorem even_outside_two_three_337 (hcurve : y^2 = f x) (hP : P.IsPrime)
    (h2 : (2 : 𝓞 K) ∉ P) (h3 : (3 : 𝓞 K) ∉ P) (h337 : (337 : 𝓞 K) ∉ P) :
    Even (multiplicity P (Ideal.span {alpha x})) := by
  apply even_away hcurve hP
  intro q hq
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · simpa using h2
  · simpa using h3
  · simpa using h337

end MO239499.At337.Parity

end

-- PrimeTwo337.lean
section

/-!
# MO 239499 · The unique prime over 2 in the (1,337) descent

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel’s PrimeTwo49 argument to the generator w in Basis337. The
residue lemmas in Regular337 apply at w = 0 modulo 2. The general
multiplicity theorem in Parity337 then gives an exact even exponent.
-/

namespace MO239499.At337.Two
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral

/-- The ideal generated by 2 and the chosen cubic root. -/
noncomputable def primeTwo : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), w}

variable {P : Ideal (𝓞 K)} {x y : ℚ}

/-- The reduction of the cubic modulo 2 is T³. -/
theorem w_mem (hP : P.IsPrime) (h2 : (2 : 𝓞 K) ∈ P) : w ∈ P := by
  apply hP.mem_of_pow_mem 3
  have he : w^3 = 2 * (298196 * w - 88637145) := by
    have ht := w_root
    unfold cubic at ht
    linear_combination ht
  rw [he]
  exact P.mul_mem_right _ h2

/-- Both conclusions use the residue r = 0 in the full integer ring. -/
theorem over_data (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K)) :
    P = primeTwo ∧ Ideal.absNorm P = 2 := by
  have : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP.2
  have hm := (Ideal.mem_of_liesOver P (Ideal.span {(2 : ℤ)}) (2 : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  have ht := w_mem hP.1 (by simpa using hm)
  have hzero : w - ((0 : ℕ) : 𝓞 K) ∈ P := by simpa using ht
  have : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa using hP.2
  constructor
  · simpa [primeTwo] using Regular.eq_span_of_residue (p := 2) hzero
  · exact Regular.absNorm_of_residue (p := 2) hzero

/-- Lying over gives existence, so the description of the prime is nonvacuous. -/
theorem primeTwo_over : primeTwo ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K) := by
  have h2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime h2
  obtain ⟨⟨Q, hQ⟩⟩ := (Ideal.span {(2 : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  rw [← (over_data hQ).1]
  exact hQ

theorem primesOver_two :
    Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K) = {primeTwo} := by
  ext P
  rw [Set.mem_singleton_iff]
  exact ⟨fun hP => (over_data hP).1, fun he => he.symm ▸ primeTwo_over⟩

theorem norm_two : Ideal.absNorm primeTwo = 2 := (over_data primeTwo_over).2

/-- At 2 there is only one prime even before restricting to divisors of (α). -/
theorem multiplicity_two (hcurve : y^2 = f x) :
    multiplicity primeTwo (Ideal.span {alpha x}) = 2 * y.num.natAbs.factorization 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Parity.multiplicity_of_unique (p := 2) hcurve norm_two
  intro Q hQ _
  exact (over_data (P := Q) (by simpa using hQ)).1

theorem even_of_over (hcurve : y^2 = f x)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K)) :
    Even (multiplicity P (Ideal.span {alpha x})) := by
  rw [(over_data hP).1, multiplicity_two hcurve, two_mul]
  exact ⟨_, rfl⟩

/-- The possible rational primes below a prime of odd multiplicity. -/
def remaining : Finset ℕ := {3, 337}

theorem odd_support (hcurve : y^2 = f x) (hP : P.IsPrime)
    (hodd : ¬ Even (multiplicity P (Ideal.span {alpha x}))) :
    ∃ q ∈ remaining, P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K) := by
  obtain ⟨q, hq, hover⟩ := Parity.odd_support hcurve hP hodd
  have hne : q ≠ 2 := by
    intro h
    subst q
    exact hodd (even_of_over hcurve (by simpa using hover))
  refine ⟨q, ?_, hover⟩
  simpa [Regular.exceptions, remaining, hne] using hq

/-- Every prime ideal containing neither 3 nor 337 has even multiplicity. -/
theorem even_outside_three_337 (hcurve : y^2 = f x) (hP : P.IsPrime)
    (h3 : (3 : 𝓞 K) ∉ P) (h337 : (337 : 𝓞 K) ∉ P) :
    Even (multiplicity P (Ideal.span {alpha x})) := by
  by_contra h
  obtain ⟨q, hq, hover⟩ := odd_support hcurve hP h
  have : P.LiesOver (Ideal.span {(q : ℤ)}) := hover.2
  have hm := (Ideal.mem_of_liesOver P (Ideal.span {(q : ℤ)}) (q : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  simp only [remaining, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact h3 (by simpa using hm)
  · exact h337 (by simpa using hm)

end MO239499.At337.Two

end

-- Distinguished337.lean
section

/-!
# MO 239499 · Two distinguished primes in the (1,337) descent

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel's Distinguished49 proof. Evaluation at w = 448 sends
the generator cubic to 6066 and θ to 2687. Both 3 and 337 divide 3033
and neither divides 2687. At any other prime over the same p, the
identity in Regular.theta_relation forces θ to vanish modulo that prime.
-/

noncomputable section
namespace MO239499.At337.Distinguished
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral

variable {p : ℕ} {P : Ideal (𝓞 K)} {x y : ℚ}

theorem arithmetic (hp : p ∈ Two.remaining) :
    p.Prime ∧ p ∣ 6066 ∧ p ∣ 3033 ∧ ¬ p ∣ 2687 := by
  simp only [Two.remaining, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- The same generator value works in both characteristics. -/
theorem eval_448 {R : Type*} [CommRing R] :
    cubic (448 : R) = 6066 ∧ (448 : R)^2 + 448*448 - 398721 = 2687 := by
  unfold cubic
  constructor <;> ring

theorem root_448 (hp : p ∈ Two.remaining) :
    cubic ((448 : ℕ) : ZMod p) = 0 := by
  have he : cubic ((448 : ℕ) : ZMod p) = ((6066 : ℕ) : ZMod p) := by
    simp only [Nat.cast_ofNat, (eval_448 (R := ZMod p)).1]
  rw [he, ZMod.natCast_eq_zero_iff]
  exact (arithmetic hp).2.1

theorem theta_image (hp : p ∈ Two.remaining) :
    residue ((448 : ℕ) : ZMod p) (root_448 hp) theta337 = 2687 := by
  simp only [theta337_eq, map_sub, map_add, map_pow, map_mul, map_ofNat, residue_w]
  push_cast
  exact (eval_448 (R := ZMod p)).2

/-- Evaluation at any integral residue of a root realizes the corresponding
two-generator ideal as a kernel in the full ring of integers. -/
theorem kernel_eq [Fact p.Prime] (r : ℕ) (hr : cubic (r : ZMod p) = 0) :
    RingHom.ker (residue (r : ZMod p) hr) ∈
      Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ∧
    RingHom.ker (residue (r : ZMod p) hr) = Ideal.span {(p : 𝓞 K), w - (r : 𝓞 K)} ∧
    Ideal.absNorm (RingHom.ker (residue (r : ZMod p) hr)) = p := by
  let φ := residue (r : ZMod p) hr
  have ho : (RingHom.ker φ).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    ext z
    rw [Ideal.mem_span_singleton, Ideal.mem_under, RingHom.mem_ker,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have ht : w - (r : 𝓞 K) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    exact residue_w _ _
  exact ⟨⟨RingHom.ker_isPrime φ, ho⟩, Regular.eq_span_of_residue (p := p) ht,
    Regular.absNorm_of_residue (p := p) ht⟩

/-- The prime of interest is cut out by w ≡ 448 modulo p. -/
def place (p : ℕ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), w - ((448 : ℕ) : 𝓞 K)}

/-- This ideal has norm p and is the kernel of the evaluation map. -/
theorem place_data (hp : p ∈ Two.remaining) :
    place p ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ∧
    Ideal.absNorm (place p) = p ∧
    place p = RingHom.ker (residue ((448 : ℕ) : ZMod p) (root_448 hp)) := by
  let : Fact p.Prime := ⟨(arithmetic hp).1⟩
  obtain ⟨ho, he, hn⟩ := kernel_eq 448 (root_448 hp)
  rw [place, ← he]
  exact ⟨ho, hn, rfl⟩

/-- At this prime the congruence is a ≡ 2687b for reduced x = a/b. -/
theorem place_dvd_iff (hp : p ∈ Two.remaining) :
    place p ∣ Ideal.span {alpha x} ↔ (p : ℤ) ∣ x.num - 2687 * (x.den : ℤ) := by
  rw [(place_data hp).2.2, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    RingHom.mem_ker, alpha, map_sub, map_intCast, map_mul, map_natCast,
    theta_image hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  ring_nf

/-- At every other prime over the same p, θ reduces to zero. -/
theorem other_root (hp : p ∈ Two.remaining)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hne : P ≠ place p) : theta337 ∈ P := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hm : (3033 : 𝓞 K) ∈ P := by
    have hz : (3033 : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      Ideal.mem_span_singleton.mpr (by exact_mod_cast (arithmetic hp).2.2.1)
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) _).mp hz
  have h : (theta337 + 3033) * (448 - w) ∈ P := by
    rw [Regular.theta_relation, show (6066 : 𝓞 K) = 3033 + 3033 by ring]
    exact P.add_mem hm hm
  have hne' : 448 - w ∉ P := by
    intro ht
    apply hne
    apply Regular.eq_span_of_residue (p := p) (r := 448)
    simpa only [Nat.cast_ofNat, neg_sub] using P.neg_mem ht
  simpa only [add_sub_cancel_right] using P.sub_mem ((hP.1.mem_or_mem h).resolve_right hne') hm

/-- The complementary factors can only divide when p divides num(x). -/
theorem other_dvd (hp : p ∈ Two.remaining)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hne : P ≠ place p) (hd : P ∣ Ideal.span {alpha x}) :
    (p : ℤ) ∣ x.num := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hα := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hd)
  have h := P.add_mem hα (P.mul_mem_left (x.den : 𝓞 K) (other_root hp hP hne))
  rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)})]
  simpa [alpha] using h

/-- Reduced coordinates preclude both congruences at the same prime. -/
theorem incompatible (hp : p ∈ Two.remaining)
    (ha : (p : ℤ) ∣ x.num - 2687 * (x.den : ℤ))
    (hb : (p : ℤ) ∣ x.num) : False := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (arithmetic hp).1)
  have h : (p : ℤ) ∣ 2687 * (x.den : ℤ) := by
    simpa only [sub_sub_cancel] using dvd_sub hb ha
  have hn : ¬ (p : ℤ) ∣ 2687 := by exact_mod_cast (arithmetic hp).2.2.2
  have hd := (hp'.dvd_or_dvd h).resolve_left hn
  exact hp'.not_isUnit (x.isCoprime_num_den.isUnit_of_dvd' hb hd)

/-- If the distinguished ideal divides, it is the only divisor above p. -/
theorem unique (hp : p ∈ Two.remaining)
    (hd : place p ∣ Ideal.span {alpha x})
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hdP : P ∣ Ideal.span {alpha x}) : P = place p := by
  by_contra hne
  exact incompatible (x := x) hp ((place_dvd_iff hp).mp hd) (other_dvd hp hP hne hdP)

/-- Exact exponent when the distinguished ideal occurs. -/
theorem multiplicity_of_dvd (hp : p ∈ Two.remaining) (hcurve : y^2 = f x)
    (hd : place p ∣ Ideal.span {alpha x}) :
    multiplicity (place p) (Ideal.span {alpha x}) = 2 * y.num.natAbs.factorization p := by
  let : Fact p.Prime := ⟨(arithmetic hp).1⟩
  exact Parity.multiplicity_of_unique hcurve (place_data hp).2.1
    (fun _ hP hdP => unique hp hd hP hdP)

/-- A single parity result for both distinguished ideals, including nondivisors. -/
theorem even_place (hp : p ∈ Two.remaining) (hcurve : y^2 = f x) :
    Even (multiplicity (place p) (Ideal.span {alpha x})) := by
  by_cases hd : place p ∣ Ideal.span {alpha x}
  · rw [multiplicity_of_dvd hp hcurve hd, two_mul]
    exact ⟨_, rfl⟩
  · rw [multiplicity_eq_zero.mpr hd]
    exact ⟨0, rfl⟩

/-- Any odd exponent must come from the complementary factor of the cubic.
In particular p divides the numerator of x in lowest terms. -/
theorem odd_support (hcurve : y^2 = f x) (hP : P.IsPrime)
    (hodd : ¬ Even (multiplicity P (Ideal.span {alpha x}))) :
    ∃ p ∈ Two.remaining, P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ∧
      P ≠ place p ∧ theta337 ∈ P ∧ (p : ℤ) ∣ x.num := by
  obtain ⟨p, hp, hover⟩ := Two.odd_support hcurve hP hodd
  have hne : P ≠ place p := fun e => hodd (e.symm ▸ even_place hp hcurve)
  have hd : P ∣ Ideal.span {alpha x} := by
    by_contra h
    apply hodd
    rw [multiplicity_eq_zero.mpr h]
    exact ⟨0, rfl⟩
  exact ⟨p, hp, hover, hne, other_root hp hover hne, other_dvd hp hover hne hd⟩

end MO239499.At337.Distinguished

end
end

-- NormValuation13.lean
section

/-!
Two lemmas on the norm of an ideal by sonyafarmer54-art.
Extracted from the weakBSD proof with Mathlib imports in place of the
project reduction module. See LICENSE-upstream.txt for the Apache 2.0 license.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H1.lean#L10-L53 (via LTS Wiki)
theorem MO239499.At337.IdealNorm.discfact_prime (K : Type) [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (P0 : Ideal (NumberField.RingOfIntegers K)) (hP0 : P0.IsPrime) (h0 : P0 ≠ ⊥) :
    (P0 ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K) ∧
      (Ideal.absNorm P0).factorization q = (Ideal.span {(q : ℤ)}).inertiaDeg' P0) ∨
    (P0 ∉ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K) ∧
      (Ideal.absNorm P0).factorization q = 0) := by
  classical
  have hN0 : Ideal.absNorm P0 ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)
  have hNmem : ((Ideal.absNorm P0 : ℕ) : ℤ) ∈ P0.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap]
    simpa using Ideal.absNorm_mem P0
  have hu0 : P0.under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hNmem
    exact hN0 (by exact_mod_cast hNmem)
  have hup : (P0.under ℤ).IsPrime := inferInstance
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal (P0.under ℤ)).principal
  have hn' : P0.under ℤ = Ideal.span {n} := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hu0
    rw [hn']
    exact Ideal.span_singleton_eq_bot.2 rfl
  have hnp : Prime n := (Ideal.span_singleton_prime hn0).1 (hn' ▸ hup)
  have hp : (n.natAbs).Prime := Int.prime_iff_natAbs_prime.1 hnp
  have hlo : P0.LiesOver (Ideal.span {(n.natAbs : ℤ)}) := ⟨by rw [Int.span_natAbs, ← hn']⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg' P0 hp
  by_cases hpq : n.natAbs = q
  · subst hpq
    exact Or.inl ⟨⟨hP0, hlo⟩, by rw [hN, hp.factorization_pow, Finsupp.single_eq_same]⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨-, hlo'⟩
      have h1 : Ideal.span {(q : ℤ)} = Ideal.span {(n.natAbs : ℤ)} := by
        rw [hlo'.over, ← hlo.over]
      have h2 : (q : ℤ) ∈ Ideal.span {(n.natAbs : ℤ)} := by
        rw [← h1]
        exact Ideal.mem_span_singleton_self _
      rw [Ideal.mem_span_singleton] at h2
      have h3 : n.natAbs ∣ q := by exact_mod_cast h2
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h3)
    · rw [hN]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H1.lean#L57-L114 (via LTS Wiki)
theorem MO239499.At337.IdealNorm.discfact_ideal (K : Type) [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (S : Finset (Ideal (NumberField.RingOfIntegers K)))
    (hS : ∀ P, P ∈ S ↔
      P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (NumberField.RingOfIntegers K))
    (hSp : ∀ P ∈ S, Prime P)
    (J : Ideal (NumberField.RingOfIntegers K)) (hJ : J ≠ 0) :
    (Ideal.absNorm J).factorization q =
      ∑ P ∈ S, multiplicity P J * (Ideal.span {(q : ℤ)}).inertiaDeg' P := by
  classical
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun J : Ideal (NumberField.RingOfIntegers K) => J ≠ 0 →
      (Ideal.absNorm J).factorization q =
        ∑ P ∈ S, multiplicity P J * (Ideal.span {(q : ℤ)}).inertiaDeg' P) J ?_ ?_ ?_ hJ
  · intro h
    exact absurd rfl h
  · intro x hx _
    rw [Ideal.isUnit_iff] at hx
    subst hx
    rw [Ideal.absNorm_top, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro P hP
    have hPu : ¬ IsUnit P := (hSp P hP).not_isUnit
    rw [multiplicity_of_isUnit_right hPu (Ideal.isUnit_iff.2 rfl), zero_mul]
  · intro a p ha hp ih _
    have ih' := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hNp : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.1 h)
    have hNa : Ideal.absNorm a ≠ 0 := fun h => ha (Ideal.absNorm_eq_zero_iff.1 h)
    rw [map_mul, Nat.factorization_mul hNp hNa, Finsupp.add_apply, ih']
    have hsplit : ∑ P ∈ S, multiplicity P (p * a) * (Ideal.span {(q : ℤ)}).inertiaDeg' P =
        ∑ P ∈ S, multiplicity P p * (Ideal.span {(q : ℤ)}).inertiaDeg' P +
        ∑ P ∈ S, multiplicity P a * (Ideal.span {(q : ℤ)}).inertiaDeg' P := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro P hP
      rw [multiplicity_mul (hSp P hP)
        (FiniteMultiplicity.of_prime_left (hSp P hP) (mul_ne_zero hp.ne_zero ha)), add_mul]
    rw [hsplit]
    congr 1
    have hother : ∀ P ∈ S, P ≠ p → multiplicity P p = 0 := by
      intro P hP hne
      rw [multiplicity_eq_zero]
      intro hd
      exact hne (associated_iff_eq.1 (((hSp P hP).dvd_prime_iff_associated hp).1 hd))
    rcases MO239499.At337.IdealNorm.discfact_prime K q hq p hpP hp0 with ⟨hmem, hfac⟩ | ⟨hnot, hfac⟩
    · have hpS : p ∈ S := (hS p).2 hmem
      rw [hfac, Finset.sum_eq_single_of_mem p hpS
        (fun P hP hne => by rw [hother P hP hne, zero_mul]), multiplicity_self, one_mul]
    · rw [hfac]
      symm
      apply Finset.sum_eq_zero
      intro P hP
      have hne : P ≠ p := by
        rintro rfl
        exact hnot ((hS P).1 hP)
      rw [hother P hP hne, zero_mul]

end

-- Split337.lean
section

/-!
# MO 239499 · The two pairs of prime ideals for (1,337)

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel's SplitThree49 to treat both rational primes together.
The norm formula is sonyafarmer54-art's OMA.discfact_ideal (LTS Wiki 273031).
The remaining two exponents at each p have equal parity. At 337 the
known point realizes two odd exponents.
-/

noncomputable section
namespace MO239499.At337.Split
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral

variable {p r s : ℕ} {P : Ideal (𝓞 K)} {x y : ℚ}

/-- The roots r and s complement 448. The product identity is in the full
integer ring and suffices to find every prime over p containing θ. -/
structure PairData (p r s : ℕ) : Prop where
  mem : p ∈ Two.remaining
  rootL : cubic (r : ZMod p) = 0
  rootR : cubic (s : ZMod p) = 0
  neL : ((448 : ℕ) : ZMod p) ≠ (r : ZMod p)
  neR : ((448 : ℕ) : ZMod p) ≠ (s : ZMod p)
  neLR : (r : ZMod p) ≠ (s : ZMod p)
  factor : ∃ c : 𝓞 K, (w - (r : 𝓞 K)) * (w - (s : 𝓞 K)) =
    theta337 + c * (p : 𝓞 K)

/-- The other residues modulo 3 are 0 and 2. -/
theorem data_three : PairData 3 0 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ⟨132907 - 150*w, ?_⟩⟩
  rw [theta337_eq]
  push_cast
  ring

/-- The other residues modulo 337 are 81 and 145. -/
theorem data_337 : PairData 337 81 145 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ⟨1218 - 2*w, ?_⟩⟩
  rw [theta337_eq]
  push_cast
  ring

def linear (p r : ℕ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), w - (r : 𝓞 K)}

theorem linear_data [Fact p.Prime] (hr : cubic (r : ZMod p) = 0) :
    linear p r ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ∧
    Ideal.absNorm (linear p r) = p := by
  obtain ⟨ho, he, hn⟩ := Distinguished.kernel_eq r hr
  rw [he] at ho hn
  exact ⟨ho, hn⟩

/-- Evaluate w at the first root to distinguish two ideals. -/
theorem linear_ne [Fact p.Prime] (hr : cubic (r : ZMod p) = 0) (hne : (r : ZMod p) ≠ s) :
    linear p r ≠ linear p s := by
  intro he
  have ht : w - (s : 𝓞 K) ∈ linear p s :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hk : RingHom.ker (residue (r : ZMod p) hr) = linear p r :=
    (Distinguished.kernel_eq r hr).2.1
  rw [← he, ← hk, RingHom.mem_ker, map_sub, map_natCast, residue_w, sub_eq_zero] at ht
  exact hne ht

/-- The three ideals over p are pairwise distinct. -/
theorem distinct (a : PairData p r s) :
    Distinguished.place p ≠ linear p r ∧ Distinguished.place p ≠ linear p s ∧
    linear p r ≠ linear p s := by
  let : Fact p.Prime := ⟨(Distinguished.arithmetic a.mem).1⟩
  have h := Distinguished.root_448 a.mem
  exact ⟨linear_ne h a.neL, linear_ne h a.neR, linear_ne a.rootL a.neLR⟩

/-- No further prime ideal lies over p. -/
theorem primes_over (a : PairData p r s) :
    Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) =
      {Distinguished.place p, linear p r, linear p s} := by
  let : Fact p.Prime := ⟨(Distinguished.arithmetic a.mem).1⟩
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    by_cases he : P = Distinguished.place p
    · exact Or.inl he
    right
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
    have hm : (p : 𝓞 K) ∈ P := by
      simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
        (Ideal.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := a.factor
    have ht := P.add_mem (Distinguished.other_root a.mem hP he) (P.mul_mem_left c hm)
    rw [← hc] at ht
    exact (hP.1.mem_or_mem ht).imp
      (fun h => Regular.eq_span_of_residue (p := p) h)
      (fun h => Regular.eq_span_of_residue (p := p) h)
  · rintro (rfl | rfl | rfl)
    · exact (Distinguished.place_data a.mem).1
    · exact (linear_data a.rootL).1
    · exact (linear_data a.rootR).1

/-- A prime of absolute norm p has residue degree one over p. -/
theorem inertia_one (hp : p.Prime)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hn : Ideal.absNorm P = p) : (Ideal.span {(p : ℤ)}).inertiaDeg' P = 1 := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have he := Ideal.absNorm_eq_pow_inertiaDeg' P hp
  rw [hn] at he
  apply Nat.pow_right_injective hp.two_le
  simpa only [pow_one] using he.symm

/-- The valuation at p of the norm of a nonzero ideal is the sum of
its three prime exponents, all with weight one. -/
theorem norm_sum (a : PairData p r s) (J : Ideal (𝓞 K)) (hJ : J ≠ 0) :
    (Ideal.absNorm J).factorization p =
      multiplicity (Distinguished.place p) J +
        (multiplicity (linear p r) J + multiplicity (linear p s) J) := by
  classical
  have hp := a.mem
  have hp' := (Distinguished.arithmetic hp).1
  let : Fact p.Prime := ⟨hp'⟩
  let S : Finset (Ideal (𝓞 K)) := {Distinguished.place p, linear p r, linear p s}
  have hS : ∀ P, P ∈ S ↔ P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) := by
    intro P
    simp only [S, primes_over a, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have h0 : Ideal.span {(p : ℤ)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp'.ne_zero
  have hSp : ∀ P ∈ S, Prime P :=
    fun P hm => Ideal.prime_of_mem_primesOver h0 ((hS P).mp hm)
  have hsum := MO239499.At337.IdealNorm.discfact_ideal K p hp' S hS hSp J hJ
  obtain ⟨h0r, h0s, hrs⟩ := distinct a
  have hm0 : Distinguished.place p ∉ ({linear p r, linear p s} : Finset _) := by
    simp [h0r, h0s]
  have hmr : linear p r ∉ ({linear p s} : Finset _) := by simp [hrs]
  have hD := inertia_one hp' (Distinguished.place_data hp).1 (Distinguished.place_data hp).2.1
  have hR := inertia_one hp' (linear_data a.rootL).1 (linear_data a.rootL).2
  have hS' := inertia_one hp' (linear_data a.rootR).1 (linear_data a.rootR).2
  simpa only [S, Finset.sum_insert hm0, Finset.sum_insert hmr, Finset.sum_singleton,
    hD, hR, hS', mul_one] using hsum

/-- At every affine rational point the three exponents sum to twice vₚ(|num(y)|). -/
theorem point_sum (a : PairData p r s) (hc : y^2 = f x) :
    multiplicity (Distinguished.place p) (Ideal.span {alpha x}) +
      (multiplicity (linear p r) (Ideal.span {alpha x}) +
       multiplicity (linear p s) (Ideal.span {alpha x})) =
      2 * y.num.natAbs.factorization p := by
  have hn : Ideal.span {alpha x} ≠ (0 : Ideal (𝓞 K)) := by
    simpa using alpha_ne_zero x
  rw [← norm_sum a _ hn, span_norm hc, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- The even distinguished exponent leaves the two others with equal parity. -/
theorem same_parity (a : PairData p r s) (hc : y^2 = f x) :
    Even (multiplicity (linear p r) (Ideal.span {alpha x})) ↔
    Even (multiplicity (linear p s) (Ideal.span {alpha x})) := by
  have ht : Even (multiplicity (Distinguished.place p) (Ideal.span {alpha x}) +
      (multiplicity (linear p r) (Ideal.span {alpha x}) +
       multiplicity (linear p s) (Ideal.span {alpha x}))) := by
    rw [point_sum a hc, two_mul]
    exact ⟨_, rfl⟩
  exact Nat.even_add.mp ((Nat.even_add.mp ht).mp (Distinguished.even_place a.mem hc))

/-- Equal parity within each pair, in terms of the four explicit ideals. -/
theorem both_pairs (hc : y^2 = f x) :
    (Even (multiplicity (Ideal.span {(3 : 𝓞 K), w}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(3 : 𝓞 K), w - 2}) (Ideal.span {alpha x}))) ∧
    (Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 81}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 145}) (Ideal.span {alpha x}))) := by
  simpa [linear] using And.intro (same_parity data_three hc) (same_parity data_337 hc)

/-- Every prime ideal with odd exponent belongs to one of these two pairs. -/
theorem odd_in_pairs (hc : y^2 = f x) (hP : P.IsPrime)
    (ho : ¬ Even (multiplicity P (Ideal.span {alpha x}))) :
    (P = linear 3 0 ∨ P = linear 3 2) ∨ (P = linear 337 81 ∨ P = linear 337 145) := by
  obtain ⟨q, hq, hv, hne, _, _⟩ := Distinguished.odd_support hc hP ho
  simp only [Two.remaining, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · rw [primes_over data_three] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    exact Or.inl (hv.resolve_left hne)
  · rw [primes_over data_337] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    exact Or.inr (hv.resolve_left hne)

/-- At any complementary prime the numerator test is also sufficient. -/
theorem other_dvd_iff (hp : p ∈ Two.remaining)
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K))
    (hne : P ≠ Distinguished.place p) :
    P ∣ Ideal.span {alpha x} ↔ (p : ℤ) ∣ x.num := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  constructor
  · exact Distinguished.other_dvd hp hP hne
  · intro hn
    have hz : x.num ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton.mpr hn
    have hx : (x.num : 𝓞 K) ∈ P := by
      simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) x.num).mp hz
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, alpha]
    exact P.sub_mem hx (P.mul_mem_left _ (Distinguished.other_root hp hP hne))

/-- Both exponents are one if p divides the numerator of x and divides
the absolute numerator of y exactly once. -/
theorem both_one (a : PairData p r s) (hc : y^2 = f x)
    (ha : (p : ℤ) ∣ x.num) (hd : y.num.natAbs.factorization p = 1) :
    multiplicity (linear p r) (Ideal.span {alpha x}) = 1 ∧
    multiplicity (linear p s) (Ideal.span {alpha x}) = 1 ∧
    multiplicity (Distinguished.place p) (Ideal.span {alpha x}) = 0 := by
  let : Fact p.Prime := ⟨(Distinguished.arithmetic a.mem).1⟩
  obtain ⟨h0r, h0s, _⟩ := distinct a
  have hR := multiplicity_pos_of_dvd
    ((other_dvd_iff (x := x) a.mem (linear_data a.rootL).1 (Ne.symm h0r)).mpr ha)
  have hS := multiplicity_pos_of_dvd
    ((other_dvd_iff (x := x) a.mem (linear_data a.rootR).1 (Ne.symm h0s)).mpr ha)
  have ht := point_sum a hc
  rw [hd, mul_one] at ht
  omega

/-- Both primes above 337 can have odd multiplicity at the same point. -/
theorem known_exponents :
    (1314793933724933 / 1674^3 : ℚ)^2 = f (9365220901 / 1674^2) ∧
    multiplicity (linear 337 81) (Ideal.span {alpha (9365220901 / 1674^2)}) = 1 ∧
    multiplicity (linear 337 145) (Ideal.span {alpha (9365220901 / 1674^2)}) = 1 ∧
    multiplicity (Distinguished.place 337) (Ideal.span {alpha (9365220901 / 1674^2)}) = 0 := by
  refine ⟨known_point, both_one data_337 known_point (by decide +kernel) ?_⟩
  have hb : (1314793933724933 / 1674^3 : ℚ).num.natAbs = 1314793933724933 :=
    by decide +kernel
  have hp : Nat.Prime 337 := (Distinguished.arithmetic data_337.mem).1
  have hd (k : ℕ) : 337^k ∣ (1314793933724933 : ℕ) ↔
      k ≤ (1314793933724933 : ℕ).factorization 337 :=
    hp.pow_dvd_iff_le_factorization (by decide)
  rw [hb]
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge (mt (hd 2).mpr (by decide))))
    ((hd 1).mp (by decide))

end MO239499.At337.Split

end
end

-- PairSquare337.lean
section

/-!
# MO 239499 · Two parity tests for products of point ideals at (1,337)

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt PairSquare49 to the two pairs of primes in Split337. Reuse the
Dedekind-domain arguments in PairSquare49, originally from PairSquare731,
IntegralPair731 and CParity731. Compare jackpohladai's reconstruction by
prime counts (Wiki 168618) and evnsnclr's criterion (Wiki 2225021).

For two rational affine points, the product of their integral numerator
ideals is a square ideal exactly when the two recorded parities agree.
The square root is an integral ideal. No principality assumption is needed.
-/

noncomputable section
namespace MO239499.At337.PairSquare
open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral
open UniqueFactorizationMonoid

section HalfPowers

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The finite product of the distinct prime factors with exponents halved. -/
def halfIdeal (I : Ideal R) : Ideal R := by
  classical
  exact ∏ P ∈ (normalizedFactors I).toFinset, P ^ (multiplicity P I / 2)

/-- Even prime exponents suffice in any Dedekind domain. -/
theorem halfIdeal_sq {I : Ideal R} (hn : I ≠ 0)
    (he : ∀ P : Ideal R, P.IsPrime → Even (multiplicity P I)) :
    I = halfIdeal I ^ 2 := by
  classical
  unfold halfIdeal
  rw [← Finset.prod_pow]
  calc
    I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hn).symm
    _ = ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P :=
      Finset.prod_multiset_count _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro P hP
      have hp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      have hc : multiplicity P I = (normalizedFactors I).count P := by
        rw [multiplicity_eq_count_normalizedFactors hp.irreducible hn, normalize_eq]
      rw [← hc, ← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (he P
        (Ideal.isPrime_of_prime hp)))]

/-- Matching exponent parities at every nonzero prime ideal. -/
def SameParity (I J : Ideal R) : Prop :=
  ∀ P : Ideal R, P.IsPrime → P ≠ 0 →
    (Even (multiplicity P I) ↔ Even (multiplicity P J))

/-- At the zero prime the multiplicity vanishes for a nonzero product.
At a nonzero prime the two exponents add. -/
theorem product_even {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (he : SameParity I J) (P : Ideal R) (hP : P.IsPrime) :
    Even (multiplicity P (I * J)) := by
  have hn := mul_ne_zero hi hj
  by_cases hp : P = 0
  · have hd : ¬ P ∣ I * J := by
      rw [hp, zero_dvd_iff]
      exact hn
    rw [multiplicity_eq_zero.mpr hd]
    exact ⟨0, rfl⟩
  · have hprime : Prime P := Ideal.prime_of_isPrime hp hP
    rw [multiplicity_mul hprime (FiniteMultiplicity.of_prime_left hprime hn)]
    exact Nat.even_add.mpr (he P hP hp)

/-- The ideal identity needs no assumption on the class group. -/
theorem product_eq_square {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (he : SameParity I J) :
    I * J = halfIdeal (I * J) ^ 2 :=
  halfIdeal_sq (mul_ne_zero hi hj) (product_even hi hj he)

/-- Converse to product_eq_square for a nonzero product. -/
theorem same_of_square {I J L : Ideal R} (hn : I * J ≠ 0) (h : I * J = L ^ 2) :
    SameParity I J := by
  intro P hP hp
  have hp' : Prime P := Ideal.prime_of_isPrime hp hP
  rw [pow_two] at h
  have hL : L * L ≠ 0 := h ▸ hn
  rw [← Nat.even_add, ← multiplicity_mul hp' (FiniteMultiplicity.of_prime_left hp' hn),
    h, multiplicity_mul hp' (FiniteMultiplicity.of_prime_left hp' hL)]
  exact ⟨multiplicity P L, rfl⟩

end HalfPowers

/-- The integral ideal of the numerator of x − θ. -/
def point (x : ℚ) : Ideal (𝓞 K) := Ideal.span {alpha x}

theorem point_ne_zero (x : ℚ) : point x ≠ 0 := by
  simpa [point] using alpha_ne_zero x

/-- The value true records an odd exponent. -/
def bit (P I : Ideal (𝓞 K)) : Bool := decide (¬ Even (multiplicity P I))

abbrev Pattern := Bool × Bool

/-- Read one representative of each pair, first (3,w), then (337,w − 81). -/
def pattern (I : Ideal (𝓞 K)) : Pattern :=
  (bit (Split.linear 3 0) I, bit (Split.linear 337 81) I)

theorem pattern_card : Nat.card Pattern = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

variable {I J P : Ideal (𝓞 K)} {x y u v : ℚ}

theorem bit_eq : bit P I = bit P J ↔
    (Even (multiplicity P I) ↔ Even (multiplicity P J)) := by
  simp only [bit, decide_eq_decide, not_iff_not]

theorem pattern_eq : pattern I = pattern J ↔
    (Even (multiplicity (Split.linear 3 0) I) ↔
     Even (multiplicity (Split.linear 3 0) J)) ∧
    (Even (multiplicity (Split.linear 337 81) I) ↔
     Even (multiplicity (Split.linear 337 81) J)) := by
  simp only [pattern, Prod.mk.injEq, bit_eq]

/-- The only four primes which may have odd exponent. -/
def Possible (P : Ideal (𝓞 K)) : Prop :=
  (P = Split.linear 3 0 ∨ P = Split.linear 3 2) ∨
  (P = Split.linear 337 81 ∨ P = Split.linear 337 145)

/-- Conditions on an integral ideal sufficient to recover all its parities. -/
structure Allowed (I : Ideal (𝓞 K)) : Prop where
  ne : I ≠ 0
  outside : ∀ P : Ideal (𝓞 K), P.IsPrime → ¬ Possible P → Even (multiplicity P I)
  at_three : Even (multiplicity (Split.linear 3 0) I) ↔
             Even (multiplicity (Split.linear 3 2) I)
  at_337 : Even (multiplicity (Split.linear 337 81) I) ↔
           Even (multiplicity (Split.linear 337 145) I)

/-- The curve equation alone supplies the required conditions. -/
theorem allowed_point (hx : y^2 = f x) : Allowed (point x) := by
  refine ⟨point_ne_zero x, ?_, Split.same_parity Split.data_three hx,
    Split.same_parity Split.data_337 hx⟩
  intro P hP hout
  by_contra ho
  exact hout (Split.odd_in_pairs hx hP ho)

theorem even_at_zero (hi : I ≠ 0) : Even (multiplicity (0 : Ideal (𝓞 K)) I) := by
  rw [multiplicity_eq_zero.mpr (by rwa [zero_dvd_iff] : ¬ (0 : Ideal (𝓞 K)) ∣ I)]
  exact ⟨0, rfl⟩

theorem even_mul (hi : I ≠ 0) (hj : J ≠ 0) (hP : P.IsPrime) :
    Even (multiplicity P (I * J)) ↔ (Even (multiplicity P I) ↔ Even (multiplicity P J)) := by
  by_cases hp : P = 0
  · subst P
    exact iff_of_true (even_at_zero (mul_ne_zero hi hj))
      (iff_of_true (even_at_zero hi) (even_at_zero hj))
  have hp' : Prime P := Ideal.prime_of_isPrime hp hP
  rw [multiplicity_mul hp' (FiniteMultiplicity.of_prime_left hp' (mul_ne_zero hi hj))]
  exact Nat.even_add

theorem pair_primes {p r s : ℕ} (a : Split.PairData p r s) :
    (Split.linear p r).IsPrime ∧ (Split.linear p s).IsPrime := by
  let : Fact p.Prime := ⟨(Distinguished.arithmetic a.mem).1⟩
  exact ⟨(Split.linear_data a.rootL).1.1, (Split.linear_data a.rootR).1.1⟩

/-- The parity conditions are stable under products. -/
theorem Allowed.mul (hi : Allowed I) (hj : Allowed J) : Allowed (I * J) := by
  refine ⟨mul_ne_zero hi.ne hj.ne, ?_, ?_, ?_⟩
  · intro P hP hout
    exact (even_mul hi.ne hj.ne hP).mpr
      (iff_of_true (hi.outside P hP hout) (hj.outside P hP hout))
  · obtain ⟨ha, hb⟩ := pair_primes Split.data_three
    rw [even_mul hi.ne hj.ne ha, even_mul hi.ne hj.ne hb]
    exact iff_congr hi.at_three hj.at_three
  · obtain ⟨ha, hb⟩ := pair_primes Split.data_337
    rw [even_mul hi.ne hj.ne ha, even_mul hi.ne hj.ne hb]
    exact iff_congr hi.at_337 hj.at_337

/-- Equality at the two chosen primes gives equality at every prime. -/
theorem every_prime (hi : Allowed I) (hj : Allowed J) (he : pattern I = pattern J)
    (hP : P.IsPrime) : Even (multiplicity P I) ↔ Even (multiplicity P J) := by
  by_cases h : Possible P
  · obtain ⟨h3, h337⟩ := pattern_eq.mp he
    rcases h with (rfl | rfl) | (rfl | rfl)
    · exact h3
    · exact hi.at_three.symm.trans (h3.trans hj.at_three)
    · exact h337
    · exact hi.at_337.symm.trans (h337.trans hj.at_337)
  · exact iff_of_true (hi.outside P hP h) (hj.outside P hP h)

theorem same_at (hi : I ≠ 0) (hj : J ≠ 0) (h : SameParity I J) (hP : P.IsPrime) :
    Even (multiplicity P I) ↔ Even (multiplicity P J) := by
  by_cases hp : P = 0
  · subst P
    exact iff_of_true (even_at_zero hi) (even_at_zero hj)
  exact h P hP hp

theorem pattern_iff (hi : Allowed I) (hj : Allowed J) :
    pattern I = pattern J ↔ SameParity I J := by
  constructor
  · exact fun he _ hP _ => every_prime hi hj he hP
  · intro h
    have atP := fun {P : Ideal (𝓞 K)} (hP : P.IsPrime) => same_at hi.ne hj.ne h hP
    exact pattern_eq.mpr ⟨atP (pair_primes Split.data_three).1,
      atP (pair_primes Split.data_337).1⟩

/-- The two tests are necessary and sufficient for a square product of allowed ideals. -/
theorem product_square_iff (hi : Allowed I) (hj : Allowed J) :
    (∃ L : Ideal (𝓞 K), I * J = L ^ 2) ↔ pattern I = pattern J := by
  rw [pattern_iff hi hj]
  constructor
  · rintro ⟨L,h⟩
    exact same_of_square (mul_ne_zero hi.ne hj.ne) h
  · intro h
    exact ⟨_, product_eq_square hi.ne hj.ne h⟩

/-- The forward construction uses the ideal with all exponents halved. -/
theorem point_product_eq_sq (hx : y^2 = f x) (hu : v^2 = f u)
    (he : pattern (point x) = pattern (point u)) :
    point x * point u = halfIdeal (point x * point u) ^ 2 :=
  product_eq_square (point_ne_zero x) (point_ne_zero u)
    ((pattern_iff (allowed_point hx) (allowed_point hu)).mp he)

/-- The exact criterion for two affine rational points of the (1,337) curve. -/
theorem two_points (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal (𝓞 K), point x * point u = L ^ 2) ↔
      pattern (point x) = pattern (point u) :=
  product_square_iff (allowed_point hx) (allowed_point hu)

/-- The same equivalence, with both prime ideals displayed. -/
theorem explicit_two_points (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal (𝓞 K), Ideal.span {alpha x} * Ideal.span {alpha u} = L ^ 2) ↔
    (Even (multiplicity (Ideal.span {(3 : 𝓞 K), w}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(3 : 𝓞 K), w}) (Ideal.span {alpha u}))) ∧
    (Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 81}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 81}) (Ideal.span {alpha u}))) := by
  simpa [point, Split.linear] using
    (two_points hx hu).trans pattern_eq

/-- In any finite family of points with no square product between distinct
indices, each index must occupy a different pattern. -/
theorem at_most_four {ι : Type*} [Fintype ι] (X Y : ι → ℚ)
    (hc : ∀ i, (Y i)^2 = f (X i))
    (sep : ∀ i j, i ≠ j → ¬ ∃ L : Ideal (𝓞 K), point (X i) * point (X j) = L ^ 2) :
    Fintype.card ι ≤ 4 := by
  let g : ι → Pattern := fun i => pattern (point (X i))
  have hg : Function.Injective g := by
    intro i j hij
    by_contra h
    exact sep i j h ((two_points (hc i) (hc j)).mpr hij)
  have h := Fintype.card_le_of_injective g hg
  rw [← Nat.card_eq_fintype_card (α := Pattern), pattern_card] at h
  exact h

/-- The known point has an even exponent above 3 and an odd one above 337. -/
theorem known_pattern :
    pattern (point (9365220901 / 1674^2)) = (false, true) := by
  have ht := Split.point_sum Split.data_three known_point
  have hn : (1314793933724933 / 1674^3 : ℚ).num.natAbs = 1314793933724933 :=
    by decide +kernel
  rw [hn, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (1314793933724933 : ℕ)),
    mul_zero] at ht
  have h3 : multiplicity (Split.linear 3 0)
      (Ideal.span {alpha (9365220901 / 1674^2)}) = 0 := by omega
  unfold pattern bit point
  rw [h3, Split.known_exponents.2.1]
  decide

end MO239499.At337.PairSquare

end
end

-- MixedClass337.lean
section

/-!
# MO 239499 · The class of the pair above 3 for (1,337)

Alienchisel · December 30, 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt the class argument of MixedClass49 to the support in Split337.
Compare Principal731.class_sq_one for ClassGroup.mk0.

Write B = (3,w)(3,w−2). If a principal allowed ideal has odd first
parity, its pattern, possibly after multiplying by the known point
ideal, is the pattern of B. Thus the ordinary ideal class of B is a
square. The converse obstruction, one test and two-pattern bound use
an explicit nonsquare hypothesis. No class group computation is assumed
in the implication, or in the verification of either rational witness.
-/

noncomputable section
namespace MO239499.At337.MixedClass
open scoped NumberField nonZeroDivisors
open MO239499.At337.Local MO239499.At337.Cubic MO239499.At337.Integral
open MO239499.At337.PairSquare

variable {x y u v : ℚ} {I J P Q : Ideal (𝓞 K)}

/-- Product of the two primes above 3 containing θ. -/
def B : Ideal (𝓞 K) := Split.linear 3 0 * Split.linear 3 2

theorem three_norms :
    Ideal.absNorm (Split.linear 3 0) = 3 ∧ Ideal.absNorm (Split.linear 3 2) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨(Distinguished.arithmetic Split.data_three.mem).1⟩
  exact ⟨(Split.linear_data Split.data_three.rootL).2, (Split.linear_data Split.data_three.rootR).2⟩

theorem norm_B : Ideal.absNorm B = 9 := by
  rw [B, map_mul, three_norms.1, three_norms.2]

theorem B_ne_zero : B ≠ 0 := by
  intro he
  have h := norm_B
  rw [he, map_zero] at h
  exact (by decide : (0 : ℕ) ≠ 9) h

/-- A nonzero prime ideal has no other prime ideal divisor. -/
theorem prime_off (hp : P.IsPrime) (hq : Q.IsPrime) (hn : Q ≠ 0) (hne : P ≠ Q) :
    multiplicity P Q = 0 := by
  apply multiplicity_eq_zero.mpr
  intro hd
  exact hne ((hq.isMaximal hn).eq_of_le hp.ne_top (Ideal.dvd_iff_le.mp hd)).symm

/-- Each of the two distinct primes occurs exactly once. -/
theorem exponents_three :
    multiplicity (Split.linear 3 0) B = 1 ∧ multiplicity (Split.linear 3 2) B = 1 := by
  obtain ⟨hl, hr⟩ := pair_primes Split.data_three
  have hne := (Split.distinct Split.data_three).2.2
  have h0 : Split.linear 3 0 ≠ 0 := ne_zero_of_dvd_ne_zero B_ne_zero (dvd_mul_right _ _)
  have h2 : Split.linear 3 2 ≠ 0 := ne_zero_of_dvd_ne_zero B_ne_zero (dvd_mul_left _ _)
  have pl := Ideal.prime_of_isPrime h0 hl
  have pr := Ideal.prime_of_isPrime h2 hr
  have hn : Split.linear 3 0 * Split.linear 3 2 ≠ 0 := B_ne_zero
  constructor
  · rw [B, multiplicity_mul pl (FiniteMultiplicity.of_prime_left pl hn),
      multiplicity_self, prime_off hl hr h2 hne, add_zero]
  · rw [B, multiplicity_mul pr (FiniteMultiplicity.of_prime_left pr hn),
      multiplicity_self, prime_off hr hl h0 hne.symm, zero_add]

theorem B_off (hp : P.IsPrime) (hl : P ≠ Split.linear 3 0) (hr : P ≠ Split.linear 3 2) :
    multiplicity P B = 0 := by
  apply multiplicity_eq_zero.mpr
  intro hd
  have hprime := Ideal.prime_of_isPrime (ne_zero_of_dvd_ne_zero B_ne_zero hd) hp
  obtain ⟨ha, hb⟩ := pair_primes Split.data_three
  have h0 : Split.linear 3 0 ≠ 0 := ne_zero_of_dvd_ne_zero B_ne_zero (dvd_mul_right _ _)
  have h2 : Split.linear 3 2 ≠ 0 := ne_zero_of_dvd_ne_zero B_ne_zero (dvd_mul_left _ _)
  unfold B at hd
  rcases hprime.dvd_or_dvd hd with h | h
  · exact (multiplicity_eq_zero.mp (prime_off hp ha h0 hl)) h
  · exact (multiplicity_eq_zero.mp (prime_off hp hb h2 hr)) h

/-- The norm of each prime above 337 is too large to divide the norm of B. -/
theorem exponents_337 :
    multiplicity (Split.linear 337 81) B = 0 ∧ multiplicity (Split.linear 337 145) B = 0 := by
  let : Fact (Nat.Prime 337) := ⟨(Distinguished.arithmetic Split.data_337.mem).1⟩
  have aux {R : Ideal (𝓞 K)} (h : Ideal.absNorm R = 337) : multiplicity R B = 0 := by
    apply multiplicity_eq_zero.mpr
    intro hd
    have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
    rw [h, norm_B] at hn
    exact (by decide : ¬ (337 : ℕ) ∣ 9) hn
  exact ⟨aux (Split.linear_data Split.data_337.rootL).2,
    aux (Split.linear_data Split.data_337.rootR).2⟩

theorem B_allowed : Allowed B := by
  refine ⟨B_ne_zero, ?_, ?_, ?_⟩
  · intro P hp ho
    rw [B_off hp (fun he => ho (Or.inl (Or.inl he))) (fun he => ho (Or.inl (Or.inr he)))]
    exact ⟨0, rfl⟩
  · rw [exponents_three.1, exponents_three.2]
  · rw [exponents_337.1, exponents_337.2]

theorem B_pattern : pattern B = (true, false) := by
  unfold pattern bit
  rw [exponents_three.1, exponents_337.1]
  decide

/-- The known point has pattern (even, odd). -/
abbrev referenceX : ℚ := 9365220901 / 1674^2

theorem reference_three : Even (multiplicity (Split.linear 3 0) (point referenceX)) := by
  have ht : bit (Split.linear 3 0) (point referenceX) = false :=
    congrArg Prod.fst known_pattern
  simpa [bit] using ht

/-- The reference point reverses any bit at a prime occurring exactly once. -/
theorem flip (hi : I ≠ 0) (hp : P.IsPrime)
    (h1 : multiplicity P (point referenceX) = 1) :
    bit P (I * point referenceX) = !(bit P I) := by
  apply Bool.eq_not_iff.mpr
  rw [Ne, bit_eq, even_mul hi (point_ne_zero _) hp, h1]
  intro h
  have hn : ¬ Even (multiplicity P I) := fun he => Nat.not_even_one ((h.mpr he).mp he)
  exact hn (h.mp (iff_of_false hn Nat.not_even_one))

/-- Translation by the reference ideal reverses only the second parity. -/
theorem translate (hi : I ≠ 0) :
    pattern (I * point referenceX) = ((pattern I).1, !(pattern I).2) := by
  apply Prod.ext
  · change bit (Split.linear 3 0) (I * point referenceX) = bit (Split.linear 3 0) I
    rw [bit_eq, even_mul hi (point_ne_zero _) (pair_primes Split.data_three).1]
    simp only [reference_three, iff_true]
  · exact flip hi (pair_primes Split.data_337).1 Split.known_exponents.2.1

theorem normalize_first (hi : I ≠ 0) (h : (pattern I).1 = true) :
    pattern I = pattern B ∨ pattern (I * point referenceX) = pattern B := by
  rw [B_pattern, translate hi]
  have cases4 : ∀ b : Bool × Bool, b.1 = true →
      b = (true, false) ∨ (b.1, !b.2) = (true, false) := by decide
  exact cases4 _ h

/-- A square product with a nonzero principal ideal exhibits a square class
for the other factor. The ideal square root need not be principal. -/
theorem square_class_of_product {R : Type*} [CommRing R] [IsDedekindDomain R]
    {A B L : Ideal R} (ha : A ≠ 0) (hb : B ≠ 0) (hp : A.IsPrincipal)
    (hs : A * B = L ^ 2) :
    IsSquare (ClassGroup.mk0 (R := R) ⟨B, mem_nonZeroDivisors_of_ne_zero hb⟩) := by
  have hl : L ≠ 0 := by
    intro he
    apply mul_ne_zero ha hb
    rw [hs, he, pow_two, zero_mul]
  let a : (Ideal R)⁰ := ⟨A, mem_nonZeroDivisors_of_ne_zero ha⟩
  let b : (Ideal R)⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hb⟩
  let l : (Ideal R)⁰ := ⟨L, mem_nonZeroDivisors_of_ne_zero hl⟩
  have he : a * b = l ^ 2 := by
    rw [pow_two]
    exact Subtype.ext (show A * B = L * L by rw [hs, pow_two])
  have ht : ClassGroup.mk0 a = 1 := (ClassGroup.mk0_eq_one_iff _).mpr hp
  have hm := congrArg (ClassGroup.mk0 (R := R)) he
  rw [map_mul, map_pow, ht, one_mul] at hm
  exact (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 l, hm⟩

/-- The ordinary ideal class of the complementary pair over 3. -/
def threeClass : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨B, mem_nonZeroDivisors_of_ne_zero B_ne_zero⟩

theorem class_of_match (hi : Allowed I) (hp : I.IsPrincipal)
    (h : pattern I = pattern B) : IsSquare threeClass := by
  obtain ⟨L, hs⟩ := (product_square_iff hi B_allowed).mpr h
  exact square_class_of_product hi.ne B_ne_zero hp hs

/-- Unconditional obstruction for both patterns with odd first parity. -/
theorem principal_odd (hi : Allowed I) (hp : I.IsPrincipal)
    (h : (pattern I).1 = true) : IsSquare threeClass := by
  rcases normalize_first hi.ne h with hm | hm
  · exact class_of_match hi hp hm
  · apply class_of_match (hi.mul (allowed_point known_point)) _ hm
    obtain ⟨g, hg⟩ := hp.principal
    have he : I = Ideal.span {g} := hg
    rw [he, point, Ideal.span_singleton_mul_span_singleton]
    exact (Submodule.isPrincipal_iff _).mpr ⟨_, rfl⟩

theorem point_odd (hx : y^2 = f x)
    (h : (pattern (point x)).1 = true) : IsSquare threeClass :=
  principal_odd (allowed_point hx)
    ((Submodule.isPrincipal_iff _).mpr ⟨alpha x, rfl⟩) h

/-- With the nonsquare hypothesis every principal allowed ideal has even first parity. -/
theorem first_false (hn : ¬ IsSquare threeClass) (hi : Allowed I) (hp : I.IsPrincipal) :
    (pattern I).1 = false := by
  cases h : (pattern I).1 with
  | false => rfl
  | true => exact (hn (principal_odd hi hp h)).elim

theorem point_first (hn : ¬ IsSquare threeClass) (hx : y^2 = f x) :
    (pattern (point x)).1 = false :=
  first_false hn (allowed_point hx) ((Submodule.isPrincipal_iff _).mpr ⟨alpha x, rfl⟩)

/-- Both exponents over 3 in the complementary pair are then even. -/
theorem even_at_three (hn : ¬ IsSquare threeClass) (hx : y^2 = f x) :
    Even (multiplicity (Split.linear 3 0) (point x)) ∧
    Even (multiplicity (Split.linear 3 2) (point x)) := by
  have h : bit (Split.linear 3 0) (point x) = false := point_first hn hx
  have he : Even (multiplicity (Split.linear 3 0) (point x)) := by simpa [bit] using h
  exact ⟨he, (allowed_point hx).at_three.mp he⟩

/-- Under a single class hypothesis, the parity at (337,w−81) suffices. -/
theorem one_test (hn : ¬ IsSquare threeClass) (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal (𝓞 K), point x * point u = L ^ 2) ↔
      bit (Split.linear 337 81) (point x) = bit (Split.linear 337 81) (point u) := by
  rw [two_points hx hu]
  constructor
  · exact fun h => congrArg Prod.snd h
  · intro h
    exact Prod.ext ((point_first hn hx).trans (point_first hn hu).symm) h

theorem explicit_one_test (hn : ¬ IsSquare threeClass) (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal (𝓞 K), Ideal.span {alpha x} * Ideal.span {alpha u} = L ^ 2) ↔
    (Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 81}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(337 : 𝓞 K), w - 81}) (Ideal.span {alpha u}))) := by
  simpa [point, Split.linear] using (one_test hn hx hu).trans bit_eq

/-- A numerator coprime to 3 and 337 rules out every odd exponent. -/
theorem clear_pattern (hx : y^2 = f x) (h3 : ¬ (3 : ℤ) ∣ x.num) (h337 : ¬ (337 : ℤ) ∣ x.num) :
    pattern (point x) = (false, false) := by
  have he : ∀ P : Ideal (𝓞 K), P.IsPrime → Even (multiplicity P (point x)) := by
    intro P hp
    by_contra ho
    obtain ⟨q, hq, _, _, _, hd⟩ := Distinguished.odd_support hx hp ho
    simp only [Two.remaining, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h3 (by simpa using hd)
    · exact h337 (by simpa using hd)
  apply Prod.ext
  · change bit (Split.linear 3 0) (point x) = false
    simpa [bit] using he _ (pair_primes Split.data_three).1
  · change bit (Split.linear 337 81) (point x) = false
    simpa [bit] using he _ (pair_primes Split.data_337).1

/-- A second rational point, found from the tangent at the known point.
Its coordinates and its pattern are checked directly. -/
def secondX : ℚ := 56174202486788352804072846814972657 / 170618641691177195285211641623824
def secondY : ℚ :=
  59836994588221671906125421935024815015946846985855361 /
    2228638969715943518625453059387874731876228847168

theorem second_point : secondY^2 = f secondX := by
  norm_num [secondX, secondY, f]

theorem second_pattern : pattern (point secondX) = (false, false) :=
  clear_pattern second_point (by decide +kernel) (by decide +kernel)

/-- These two patterns occur without any hypothesis on the class group. -/
theorem two_witnesses :
    (∃ a b : ℚ, b^2 = f a ∧ pattern (point a) = (false, false)) ∧
    (∃ a b : ℚ, b^2 = f a ∧ pattern (point a) = (false, true)) :=
  ⟨⟨_, _, second_point, second_pattern⟩, ⟨_, _, known_point, known_pattern⟩⟩

/-- If [B] is nonsquare the two exhibited patterns exhaust the possibilities. -/
theorem realized (hn : ¬ IsSquare threeClass) (p : Pattern) :
    (∃ a b : ℚ, b^2 = f a ∧ pattern (point a) = p) ↔ p.1 = false := by
  constructor
  · rintro ⟨a,b,h,rfl⟩
    exact point_first hn h
  · obtain ⟨i,j⟩ := p
    change i = false → _
    intro hi
    subst i
    cases j with
    | false => exact two_witnesses.1
    | true => exact two_witnesses.2

/-- Every finite family with no square products between distinct indices
has size at most two, conditional only on the indicated ideal class. -/
theorem at_most_two (hn : ¬ IsSquare threeClass) {ι : Type*} [Fintype ι]
    (X Y : ι → ℚ) (hc : ∀ i, (Y i)^2 = f (X i))
    (sep : ∀ i j, i ≠ j → ¬ ∃ L : Ideal (𝓞 K), point (X i) * point (X j) = L ^ 2) :
    Fintype.card ι ≤ 2 := by
  let g : ι → Bool := fun i => bit (Split.linear 337 81) (point (X i))
  have hg : Function.Injective g := by
    intro i j hij
    by_contra h
    exact sep i j h ((one_test hn (hc i) (hc j)).mpr hij)
  exact (Fintype.card_le_of_injective g hg).trans (by decide)

end MO239499.At337.MixedClass

end
end

-- PrimeClass337.lean
section

/-!
# MO 239499 · Transfer to the distinguished prime of norm 3 at (1,337)

Alienchisel · 30 December 2026. On ordinarybob's R3 refined by 1-13rm0d.
Adapt the equality-of-norms argument of AtTwoThree49 to Split337.
Here the factors are distinct, so comaximality gives the inclusion
for both split primes at once. The class identity uses no class-number
calculation. The final point statements assume precisely that the
distinguished prime above 3 has nonsquare class.
-/

noncomputable section
namespace MO239499.At337.PrimeClass
open scoped NumberField nonZeroDivisors
open MO239499.At337.Cubic MO239499.At337.Integral MO239499.At337.Local
open MO239499.At337.PairSquare
open MO239499.At337.MixedClass (B B_ne_zero threeClass)

local notation "O" => 𝓞 K
variable {p r s : ℕ} {x y u v : ℚ}

/-- Containment and equal positive norms give equality of ideals. -/
theorem eq_of_norm {I J : Ideal O} (hle : I ≤ J)
    (hs : Ideal.absNorm I = Ideal.absNorm J) (hn : 0 < Ideal.absNorm J) :
    I = J := by
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr hle
  have h1 : Ideal.absNorm L = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [← map_mul, ← hL, mul_one, hs]
  rw [hL, Ideal.absNorm_eq_one_iff.mp h1, Ideal.mul_top]

theorem maximal {I : Ideal O} (hi : I.IsPrime)
    (hn : Ideal.absNorm I = p) (hp : p.Prime) : I.IsMaximal := by
  apply hi.isMaximal
  intro he
  change I = 0 at he
  rw [he, map_zero] at hn
  exact hp.ne_zero hn.symm

/-- Since the three prime ideals are distinct their product is their intersection.
The rational ideal (p) lies in all three. Both sides have norm p³. -/
theorem split_product (a : Split.PairData p r s) :
    Distinguished.place p * (Split.linear p r * Split.linear p s) =
      Ideal.span {(p : O)} := by
  have hp := (Distinguished.arithmetic a.mem).1
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,nd,_⟩ := Distinguished.place_data a.mem
  obtain ⟨hr,nr⟩ := Split.linear_data a.rootL
  obtain ⟨hs,ns⟩ := Split.linear_data a.rootR
  have md := maximal hd.1 nd hp
  have mr := maximal hr.1 nr hp
  have ms := maximal hs.1 ns hp
  obtain ⟨hdr,hds,hrs⟩ := Split.distinct a
  have hdb : Distinguished.place p ⊔ Split.linear p r * Split.linear p s = ⊤ :=
    (Ideal.sup_mul_eq_of_coprime_left (md.coprime_of_ne mr hdr)).trans
      (md.coprime_of_ne ms hds)
  have hmem (t : ℕ) : Ideal.span {(p : O)} ≤ Split.linear p t := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  symm
  apply eq_of_norm
  · rw [Ideal.mul_eq_inf_of_coprime hdb,
      Ideal.mul_eq_inf_of_coprime (mr.coprime_of_ne ms hrs)]
    exact le_inf (hmem 448) (le_inf (hmem r) (hmem s))
  · rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, finrank_three,
      map_mul, map_mul, nd, nr, ns]
    ring
  · rw [map_mul, map_mul, nd, nr, ns]
    exact Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hp.pos)

/-- The prime given by w ≡ 448 ≡ 1 (mod 3). -/
def D : Ideal O := Distinguished.place 3

theorem D_prime : D.IsPrime :=
  (Distinguished.place_data Split.data_three.mem).1.1

theorem norm_D : Ideal.absNorm D = 3 :=
  (Distinguished.place_data Split.data_three.mem).2.1

theorem D_ne_zero : D ≠ 0 := by
  intro he
  have hn := norm_D
  rw [he, map_zero] at hn
  exact Nat.prime_three.ne_zero hn.symm

/-- The complementary product B from MixedClass337 completes the factorization. -/
theorem DB : D * B = Ideal.span {(3 : O)} :=
  split_product Split.data_three

theorem split_337 :
    Distinguished.place 337 * (Split.linear 337 81 * Split.linear 337 145) =
      Ideal.span {(337 : O)} := by
  simpa only [Nat.cast_ofNat] using split_product Split.data_337

/-- The ordinary ideal class of the distinguished prime of norm 3. -/
def dClass : ClassGroup O :=
  ClassGroup.mk0 ⟨D, mem_nonZeroDivisors_of_ne_zero D_ne_zero⟩

theorem classes_mul : dClass * threeClass = 1 := by
  let d : (Ideal O)⁰ := ⟨D, mem_nonZeroDivisors_of_ne_zero D_ne_zero⟩
  let b : (Ideal O)⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero B_ne_zero⟩
  change ClassGroup.mk0 d * ClassGroup.mk0 b = 1
  rw [← map_mul]
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  exact (Submodule.isPrincipal_iff _).mpr ⟨3, DB⟩

/-- No assumption about the order of the class group is needed. -/
theorem class_eq_inv : threeClass = dClass⁻¹ :=
  eq_inv_of_mul_eq_one_right classes_mul

theorem square_iff : IsSquare threeClass ↔ IsSquare dClass := by
  rw [class_eq_inv, isSquare_inv]

theorem nonsquare_iff : (¬ IsSquare threeClass) ↔ ¬ IsSquare dClass :=
  not_congr square_iff

/-- A principal allowed ideal with odd first parity forces the single
prime class to be a square. This implication is unconditional. -/
theorem principal_odd {I : Ideal O} (hi : Allowed I) (hp : I.IsPrincipal)
    (ho : (pattern I).1 = true) : IsSquare dClass :=
  square_iff.mp (MixedClass.principal_odd hi hp ho)

theorem even_at_three (hn : ¬ IsSquare dClass) (hx : y^2 = f x) :
    Even (multiplicity (Split.linear 3 0) (point x)) ∧
    Even (multiplicity (Split.linear 3 2) (point x)) :=
  MixedClass.even_at_three (nonsquare_iff.mpr hn) hx

theorem one_test (hn : ¬ IsSquare dClass) (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal O, point x * point u = L ^ 2) ↔
      bit (Split.linear 337 81) (point x) = bit (Split.linear 337 81) (point u) :=
  MixedClass.one_test (nonsquare_iff.mpr hn) hx hu

theorem explicit_one_test (hn : ¬ IsSquare dClass) (hx : y^2 = f x) (hu : v^2 = f u) :
    (∃ L : Ideal O, Ideal.span {alpha x} * Ideal.span {alpha u} = L ^ 2) ↔
    (Even (multiplicity (Ideal.span {(337 : O), w - 81}) (Ideal.span {alpha x})) ↔
     Even (multiplicity (Ideal.span {(337 : O), w - 81}) (Ideal.span {alpha u}))) :=
  MixedClass.explicit_one_test (nonsquare_iff.mpr hn) hx hu

theorem realized (hn : ¬ IsSquare dClass) (t : Pattern) :
    (∃ a b : ℚ, b^2 = f a ∧ pattern (point a) = t) ↔ t.1 = false :=
  MixedClass.realized (nonsquare_iff.mpr hn) t

theorem at_most_two (hn : ¬ IsSquare dClass) {ι : Type*} [Fintype ι]
    (X Y : ι → ℚ) (hc : ∀ i, (Y i)^2 = f (X i))
    (sep : ∀ i j, i ≠ j → ¬ ∃ L : Ideal O, point (X i) * point (X j) = L ^ 2) :
    Fintype.card ι ≤ 2 :=
  MixedClass.at_most_two (nonsquare_iff.mpr hn) X Y hc sep

end MO239499.At337.PrimeClass

end
end

-- KernelBound337.lean
section

/-!
# MO 239499 · Parity patterns and the squaring kernel at (1,337)

Alienchisel · 30 December 2026. On ordinarybob's R3 refined by 1-13rm0d.
Reuse the GroupArgument section of Alienchisel's KernelBound49 verbatim,
including Mathlib's Subgroup.index_range. Here the nonsquare branch
has an even first bit, with both second bits realized by PrimeClass337.

The only class-group input to the combined bound is that every ideal
class is square or becomes square after multiplication by the class of
the distinguished prime D of norm 3. The two cases cover all possibilities
for [D]. There is no class number or nonsquareness assumption in that bound.
-/

noncomputable section
namespace MO239499.At337.KernelBound
open scoped NumberField
open MO239499.At337.Cubic MO239499.At337.Local
open MO239499.At337.PairSquare MO239499.At337.PrimeClass

section GroupArgument

/-- The elements whose square is the identity. -/
abbrev SqKernel (G : Type*) [CommGroup G] := ↥(powMonoidHom 2 : G →* G).ker

/-- The group of classes modulo squares. -/
abbrev ModSquares (G : Type*) [CommGroup G] := G ⧸ (powMonoidHom 2 : G →* G).range

variable {G : Type*} [CommGroup G] {q : G}

/-- Every element is already square or becomes square after multiplying by q. -/
def Covers (q : G) : Prop := ∀ c : G, IsSquare c ∨ IsSquare (c * q)

theorem trivial_coset (c : G) :
    (QuotientGroup.mk c : ModSquares G) = 1 ↔ IsSquare c := by
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range, isSquare_iff_exists_sq]
  exact exists_congr fun _ => eq_comm

/-- Applying the hypothesis to x⁻¹ gives exactly the quotient relation for x and q. -/
theorem representatives (hc : Covers q) (z : ModSquares G) :
    z = 1 ∨ z = QuotientGroup.mk q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  rcases hc x⁻¹ with h | h
  · left
    apply (trivial_coset x).mpr
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp h
    exact (isSquare_iff_exists_sq _).mpr ⟨y⁻¹, by rw [inv_pow, ← hy, inv_inv]⟩
  · right
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp h
    exact QuotientGroup.eq.mpr ⟨y, hy.symm⟩

variable [Finite G]

/-- The index of the image of a finite group endomorphism is its kernel size. -/
theorem kernel_card (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (SqKernel G) = Nat.card (ModSquares G) := by
  exact (Subgroup.index_range (f := (powMonoidHom 2 : G →* G))).symm.trans
    (Subgroup.index_eq_card _)

/-- When q itself is a square there is just one coset. -/
theorem kernel_one (hc : Covers q) (hs : IsSquare q) :
    Nat.card (SqKernel G) = 1 := by
  rw [kernel_card]
  have hz (z : ModSquares G) : z = 1 :=
    (representatives hc z).elim id (fun he => he.trans ((trivial_coset q).mpr hs))
  let : Subsingleton (ModSquares G) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact Nat.card_unique

theorem trivial_kernel (hc : Covers q) (hs : IsSquare q) (c : G) (he : c^2 = 1) :
    c = 1 := by
  have hsub := (Nat.card_eq_one_iff_unique.mp (kernel_one hc hs)).1
  let t : SqKernel G := ⟨c, MonoidHom.mem_ker.mpr he⟩
  exact congrArg Subtype.val (hsub.elim t 1)

/-- When q is nonsquare the cosets are distinct, so the kernel size is exactly two. -/
theorem kernel_two (hc : Covers q) (hn : ¬ IsSquare q) :
    Nat.card (SqKernel G) = 2 := by
  rw [kernel_card, Nat.card_eq_two_iff]
  refine ⟨1, QuotientGroup.mk q, fun he => hn ((trivial_coset q).mp he.symm), ?_⟩
  exact Set.eq_univ_of_forall fun z => representatives hc z

theorem kernel_le_two (hc : Covers q) : Nat.card (SqKernel G) ≤ 2 := by
  by_cases h : IsSquare q
  · rw [kernel_one hc h]
    exact Nat.le_succ 1
  · exact (kernel_two hc h).le

end GroupArgument

/-- Only count patterns actually attained by rational affine points. -/
abbrev Attained := {t : Pattern // ∃ x y : ℚ, y^2 = f x ∧ pattern (point x) = t}

theorem attained_le_four : Nat.card Attained ≤ 4 :=
  (Nat.card_le_card_of_injective (Subtype.val : Attained → Pattern)
    Subtype.val_injective).trans_eq pattern_card

/-- In the nonsquare case the inverse sends b to (false,b).
The theorem realized supplies both witnesses and the restriction on the first bit. -/
def secondEquiv (hn : ¬ IsSquare dClass) : Attained ≃ Bool where
  toFun t := t.val.2
  invFun b := ⟨(false,b), (realized hn (false,b)).mpr rfl⟩
  left_inv t := Subtype.ext (Prod.ext ((realized hn t.val).mp t.property).symm rfl)
  right_inv _ := rfl

theorem attained_two (hn : ¬ IsSquare dClass) : Nat.card Attained = 2 := by
  rw [Nat.card_congr (secondEquiv hn), Nat.card_eq_fintype_card, Fintype.card_bool]

local notation "Cl" => ClassGroup (𝓞 K)

/-- With a square representative, the kernel is trivial and the ambient
pattern bound suffices. -/
theorem square_case (hc : Covers dClass) (hs : IsSquare dClass) :
    Nat.card Attained ≤ 4 ∧ Nat.card (SqKernel Cl) = 1 :=
  ⟨attained_le_four, kernel_one hc hs⟩

/-- With a nonsquare representative there are exactly two choices in each factor. -/
theorem nonsquare_case (hc : Covers dClass) (hn : ¬ IsSquare dClass) :
    Nat.card Attained = 2 ∧ Nat.card (SqKernel Cl) = 2 :=
  ⟨attained_two hn, kernel_two hc hn⟩

theorem product_eq_four (hc : Covers dClass) (hn : ¬ IsSquare dClass) :
    Nat.card Attained * Nat.card (SqKernel Cl) = 4 := by
  obtain ⟨hp,hk⟩ := nonsquare_case hc hn
  rw [hp, hk]

/-- One cover hypothesis suffices in both branches. -/
theorem combined (hc : Covers dClass) :
    Nat.card Attained * Nat.card (SqKernel Cl) ≤ 4 := by
  by_cases hs : IsSquare dClass
  · obtain ⟨hp,hk⟩ := square_case hc hs
    rw [hk, mul_one]
    exact hp
  · exact (product_eq_four hc hs).le

/-- An explicit form suitable for the ideal-label count. -/
theorem combined_types
    (hc : ∀ c : ClassGroup (𝓞 K), IsSquare c ∨ IsSquare (c * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup (𝓞 K))) ≤ 4 := by
  rw [Nat.card_prod]
  exact combined hc

end MO239499.At337.KernelBound

end
end
