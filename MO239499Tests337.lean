import MO239499Cubic337
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.Basic

/-!
# MO 239499 · Prime and root certificates at 337

Alienchisel · On ordinarybob’s R3 refined by 1-13rm0d.
The interval files use the block checker at the end of this module.
-/

-- SmallPrimes337.lean
section

/-!
# MO 239499 · A finite prime-ideal test for the cover at (1,337)

Alienchisel · 30 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Reuse Alienchisel’s SmallPrimes49, specializing to the prime D over 3.
The original argument adapts PrimeCubes731, following
KSchonberg's MinkowskiClassBound.atoms_prod (PR 166999) and the norm
argument in Mathlib.NumberTheory.NumberField.ClassNumber (Baanen,
Brasca and Roblot). Transfer membership in an arbitrary submonoid of
the ideal class group. Then use the two cosets of squares from KernelBound337.

The bound B and the checks on its finite set of primes are explicit inputs.
-/

noncomputable section
namespace MO239499.At337.SmallPrimes
open scoped NumberField nonZeroDivisors
open Ideal
open MO239499.At337.KernelBound

section Group

variable {G : Type*} [CommGroup G] {q a b : G}

/-- The two permitted cosets together are closed under multiplication. -/
theorem mul_test (ha : IsSquare a ∨ IsSquare (a * q))
    (hb : IsSquare b ∨ IsSquare (b * q)) :
    IsSquare (a * b) ∨ IsSquare (a * b * q) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (ha.mul hb)
  · exact Or.inr (by rw [mul_assoc]; exact ha.mul hb)
  · exact Or.inr (by rw [mul_right_comm]; exact ha.mul hb)
  · have h := (ha.mul hb).div (IsSquare.sq q)
    rw [mul_mul_mul_comm a q b q, ← pow_two, mul_div_cancel_right] at h
    exact Or.inl h

/-- In particular, the two representatives may even coincide modulo squares. -/
def tested (q : G) : Submonoid G where
  carrier := {a | IsSquare a ∨ IsSquare (a * q)}
  one_mem' := Or.inl IsSquare.one
  mul_mem' := fun ha hb => mul_test ha hb

theorem mem_tested : a ∈ tested q ↔ IsSquare a ∨ IsSquare (a * q) := Iff.rfl

end Group

section NumberFields

variable (F : Type*) [Field F] [NumberField F]

/-- A norm cutoff for integral representatives of all ideal classes. -/
def Representatives (B : ℕ) : Prop :=
  ∀ c : ClassGroup (𝓞 F), ∃ I : (Ideal (𝓞 F))⁰,
    ClassGroup.mk0 I = c ∧ absNorm (I : Ideal (𝓞 F)) ≤ B

/-- Only nonzero prime ideals with absolute norm at most B are in the test. -/
theorem finite_primes (B : ℕ) :
    {P : (Ideal (𝓞 F))⁰ | (P : Ideal (𝓞 F)).IsPrime ∧
      absNorm (P : Ideal (𝓞 F)) ≤ B}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 F) B).subset fun _ h => h.2

def primes (B : ℕ) : Finset (Ideal (𝓞 F))⁰ := (finite_primes F B).toFinset

variable {F} {B : ℕ}

theorem mem_primes {P : (Ideal (𝓞 F))⁰} :
    P ∈ primes F B ↔ (P : Ideal (𝓞 F)).IsPrime ∧ absNorm (P : Ideal (𝓞 F)) ≤ B :=
  (finite_primes F B).mem_toFinset

/-- Lift a test on prime classes to any integral ideal within the same bound.
Every factor has norm dividing the positive norm of the original ideal. -/
theorem ideal_mem (S : Submonoid (ClassGroup (𝓞 F)))
    (test : ∀ P ∈ primes F B, ClassGroup.mk0 P ∈ S)
    (I : (Ideal (𝓞 F))⁰) (hI : absNorm (I : Ideal (𝓞 F)) ≤ B) :
    ClassGroup.mk0 I ∈ S := by
  let T : Submonoid (Ideal (𝓞 F)) :=
    (S.comap ClassGroup.mk0).map (nonZeroDivisors (Ideal (𝓞 F))).subtype
  have hn := nonZeroDivisors.coe_ne_zero I
  have hprod : (I : Ideal (𝓞 F)) ∈ T := by
    rw [← Ideal.prod_normalizedFactors_eq_self hn]
    refine T.multiset_prod_mem _ (fun P hP => ?_)
    obtain ⟨hp, hle⟩ := (Ideal.mem_normalizedFactors_iff hn).mp hP
    have hne : P ≠ 0 := by
      intro h
      rw [h] at hle
      exact hn (le_bot_iff.mp hle)
    have hdiv := Ideal.absNorm_dvd_absNorm_of_le hle
    have hbound := (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hdiv).trans hI
    let J : (Ideal (𝓞 F))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hne⟩
    have hj : J ∈ primes F B := mem_primes.mpr ⟨hp, hbound⟩
    exact ⟨J, test J hj, rfl⟩
  obtain ⟨J, hJ, he⟩ := hprod
  have hji : J = I := Subtype.ext he
  subst J
  exact hJ

/-- Under the representative bound, a finite list of tests is equivalent to
membership of all ideal classes in S. -/
theorem all_iff_primes (S : Submonoid (ClassGroup (𝓞 F))) (hr : Representatives F B) :
    (∀ c : ClassGroup (𝓞 F), c ∈ S) ↔ ∀ P ∈ primes F B, ClassGroup.mk0 P ∈ S := by
  constructor
  · exact fun h P _ => h (ClassGroup.mk0 P)
  · intro ht c
    obtain ⟨I, he, hI⟩ := hr c
    rw [← he]
    exact ideal_mem S ht I hI

/-- The test needed by the kernel bound, restricted to the finite set. -/
def PrimeTest (q : ClassGroup (𝓞 F)) (B : ℕ) : Prop :=
  ∀ P ∈ primes F B, IsSquare (ClassGroup.mk0 P) ∨ IsSquare (ClassGroup.mk0 P * q)

theorem cover_iff_primes (q : ClassGroup (𝓞 F)) (hr : Representatives F B) :
    Covers q ↔ PrimeTest q B :=
  all_iff_primes (tested q) hr

end NumberFields

section Application

open MO239499.At337.Cubic MO239499.At337.PrimeClass
variable {B : ℕ}

/-- Apply the finite reduction to the ordinary class of D = (3,w − 448). -/
theorem cover_of_small_primes (hr : Representatives K B) (ht : PrimeTest dClass B) :
    Covers dClass :=
  (cover_iff_primes dClass hr).mpr ht

/-- The conditional bound on the two ideal-level counts for (1,337). -/
theorem combined_of_small_primes (hr : Representatives K B) (ht : PrimeTest dClass B) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 K))) ≤ 4 :=
  combined (cover_of_small_primes hr ht)

/-- A direct interface for a later enumeration of the prime ideals.
Both the representative bound and the prime tests remain hypotheses. -/
theorem explicit_bound
    (hr : ∀ c : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = c ∧ absNorm (I : Ideal (𝓞 K)) ≤ B)
    (ht : ∀ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime →
      absNorm (P : Ideal (𝓞 K)) ≤ B →
      IsSquare (ClassGroup.mk0 P) ∨ IsSquare (ClassGroup.mk0 P * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup (𝓞 K))) ≤ 4 := by
  apply combined_types
  apply cover_of_small_primes (B := B) hr
  intro P hP
  exact ht P (mem_primes.mp hP).1 (mem_primes.mp hP).2

end Application
end MO239499.At337.SmallPrimes

end
end

-- Minkowski337.lean
section

/-!
# MO 239499 · Minkowski representatives for (1,337)

Alienchisel · 30 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel’s Minkowski49 to the power-basis discriminant from Cubic337.
The factor identity there extends apullin's argument (Wiki 412108).
Mathlib's sign_discr rules out a complex place in this cubic. Its
exists_ideal_in_class_of_norm_le supplies the integral representative.

No class number, prime test or external computation enters the cutoff.
The final application leaves only the bounded prime tests as hypotheses.
-/

noncomputable section
namespace MO239499.At337.Minkowski
open scoped NumberField Real nonZeroDivisors
open Module NumberField InfinitePlace Nat
open MO239499.At337.Cubic MO239499.At337.SmallPrimes
open MO239499.At337.KernelBound MO239499.At337.PrimeClass

local notation "L" => MO239499.At337.Cubic.K

/-- The discriminant of the power basis is a nonzero integer square
times the field discriminant. Its precise index is unnecessary here. -/
theorem discr_bounds : 0 < discr L ∧ |discr L| ≤ 284144762452 := by
  obtain ⟨d, hd, _⟩ := discr_and_coordinates L (powerBasis3 ℚ) powers_integral
  rw [discr_three] at hd
  have he : (284144762452 : ℤ) = d^2 * discr L := by exact_mod_cast hd
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz] at he
    norm_num at he
  have hp : 0 < d^2 := sq_pos_of_ne_zero hd0
  have hD : 0 < discr L := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    rw [← he] at hm
    norm_num at hm
  refine ⟨hD, ?_⟩
  rw [abs_of_pos hD]
  calc
    discr L ≤ d^2 * discr L := le_mul_of_one_le_left hD.le (by omega)
    _ = 284144762452 := he.symm

/-- Degree three permits zero or one complex place. Positive discriminant
forces an even number, so the signature factor in Minkowski's bound is one. -/
theorem no_complex : nrComplexPlaces L = 0 := by
  have hr := card_add_two_mul_card_eq_rank L
  rw [finrank_three] at hr
  rcases show nrComplexPlaces L = 0 ∨ nrComplexPlaces L = 1 by omega with h | h
  · exact h
  · have hs := NumberField.sign_discr L
    rw [Int.sign_eq_one_of_pos discr_bounds.1, h] at hs
    norm_num at hs

theorem real_places : nrRealPlaces L = 3 := by
  have hr := card_add_two_mul_card_eq_rank L
  rw [finrank_three, no_complex] at hr
  simpa using hr

/-- The real-valued bound in Mathlib's ideal representative theorem. -/
def minkowski : ℝ :=
  (4 / π) ^ nrComplexPlaces L *
    ((finrank ℚ L)! / (finrank ℚ L) ^ (finrank ℚ L) * √|discr L|)

theorem cubic_bound : minkowski = (2 : ℝ) / 9 * √|(discr L : ℝ)| := by
  rw [minkowski, no_complex, pow_zero, one_mul, finrank_three]
  norm_num [Nat.factorial]

/-- The strict comparison before rounding uses 284144762452 < 533053². -/
theorem minkowski_lt : minkowski < 118457 := by
  have hd : |(discr L : ℝ)| ≤ 284144762452 := by exact_mod_cast discr_bounds.2
  have hs : √|(discr L : ℝ)| < 533053 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 533053)]
    linarith only [hd]
  rw [cubic_bound]
  linarith only [hs]

/-- Every ordinary ideal class has a nonzero integral representative
of absolute norm at most 118456. -/
theorem representative (c : ClassGroup (𝓞 L)) :
    ∃ I : (Ideal (𝓞 L))⁰, ClassGroup.mk0 I = c ∧
      Ideal.absNorm (I : Ideal (𝓞 L)) ≤ 118456 := by
  obtain ⟨I, hi, hn⟩ := NumberField.exists_ideal_in_class_of_norm_le c
  refine ⟨I, hi, ?_⟩
  have hr : (Ideal.absNorm (I : Ideal (𝓞 L)) : ℝ) < 118457 :=
    lt_of_le_of_lt hn minkowski_lt
  have h : Ideal.absNorm (I : Ideal (𝓞 L)) < 118457 := by exact_mod_cast hr
  exact Nat.le_of_lt_succ h

theorem representatives : Representatives L 118456 := representative

/-- The global condition is equivalent to the finite prime test for this field. -/
theorem finite_test : Covers dClass ↔ PrimeTest dClass 118456 :=
  cover_iff_primes dClass representatives

/-- Spell out both quantifiers, using the absolute norm of the ideal.
The upper endpoint 118456 is included. -/
theorem finite_test_explicit :
    (∀ c : ClassGroup (𝓞 L), IsSquare c ∨ IsSquare (c * dClass)) ↔
    ∀ P : (Ideal (𝓞 L))⁰, (P : Ideal (𝓞 L)).IsPrime →
      Ideal.absNorm (P : Ideal (𝓞 L)) ≤ 118456 →
      IsSquare (ClassGroup.mk0 P) ∨ IsSquare (ClassGroup.mk0 P * dClass) := by
  constructor
  · exact fun hc P _ _ => hc (ClassGroup.mk0 P)
  · intro ht
    apply finite_test.mpr
    intro P hP
    exact ht P (mem_primes.mp hP).1 (mem_primes.mp hP).2

/-- The product bound now requires only the prime tests. -/
theorem combined_bound (ht : PrimeTest dClass 118456) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 L))) ≤ 4 :=
  combined_of_small_primes representatives ht

/-- The remaining hypothesis written without the auxiliary predicates. -/
theorem explicit_bound
    (ht : ∀ P : (Ideal (𝓞 L))⁰, (P : Ideal (𝓞 L)).IsPrime →
      Ideal.absNorm (P : Ideal (𝓞 L)) ≤ 118456 →
      IsSquare (ClassGroup.mk0 P) ∨ IsSquare (ClassGroup.mk0 P * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup (𝓞 L))) ≤ 4 :=
  MO239499.At337.SmallPrimes.explicit_bound (B := 118456) representative ht

end MO239499.At337.Minkowski

end
end

-- PrimeNorm337.lean
section

/-!
# MO 239499 · Prime norms suffice at (1,337)

Alienchisel · 30 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Reuse the general cubic argument from Alienchisel’s PrimeNorm49 for
the two cosets of SmallPrimes337. This uses PrimeNorm731.small_factor
and Mathlib's ClassGroup.mk0_eq_mk0_inv_iff for the principal product.

The reduction works in every cubic field and at ramified primes.
For (1,337), Minkowski337 supplies the unconditional upper cutoff.
The prime-norm tests themselves remain hypotheses of the product bound.
-/

noncomputable section
namespace MO239499.At337.PrimeNorm
open scoped NumberField nonZeroDivisors
open MO239499.At337.KernelBound MO239499.At337.SmallPrimes

/-- Multiplication by the square of the inverse preserves either allowed coset. -/
theorem inv_mem {G : Type*} [CommGroup G] {a q : G} (h : a ∈ tested q) :
    a⁻¹ ∈ tested q := by
  have hs : a⁻¹ ^ 2 ∈ tested q := mem_tested.mpr (Or.inl (IsSquare.sq _))
  have hm := (tested q).mul_mem h hs
  rwa [pow_two, ← mul_assoc, mul_inv_cancel, one_mul] at hm

/-- A principal product makes the two classes inverse to each other. -/
theorem complement {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : (Ideal R)⁰} {q : ClassGroup R} {a : R} (ha : a ≠ 0)
    (he : (I : Ideal R) * (J : Ideal R) = Ideal.span {a})
    (hj : ClassGroup.mk0 J ∈ tested q) : ClassGroup.mk0 I ∈ tested q := by
  have hi : ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a, ha, he⟩
  rw [hi]
  exact inv_mem hj

/-- The two exponents sum to three, so at least one is zero or one. -/
theorem small_factor {p m n : ℕ} (hp : Nat.Prime p) (h : m * n = p^3) :
    (m = 1 ∨ m = p) ∨ (n = 1 ∨ n = p) := by
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show m ∣ p^3 from ⟨n,h.symm⟩)
  have hn : n = p^(3-k) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
    rw [← pow_add, Nat.add_sub_of_le hk]
    exact h
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> simp [hn]

section CubicTest

variable {F : Type*} [Field F] [NumberField F]
variable {q : ClassGroup (𝓞 F)} {B p : ℕ}

/-- It suffices to test either factor of the ideal generated by p.
The norm identity uses only the degree of F. -/
theorem divisor_test (hd : Module.finrank ℚ F = 3) (hp : p.Prime)
    (ht : ∀ J : (Ideal (𝓞 F))⁰, Ideal.absNorm (J : Ideal (𝓞 F)) = p →
      ClassGroup.mk0 J ∈ tested q)
    (I : (Ideal (𝓞 F))⁰) (hi : (I : Ideal (𝓞 F)) ∣ Ideal.span {(p : 𝓞 F)}) :
    ClassGroup.mk0 I ∈ tested q := by
  have hs : ∀ J : (Ideal (𝓞 F))⁰, Ideal.absNorm (J : Ideal (𝓞 F)) = 1 ∨
      Ideal.absNorm (J : Ideal (𝓞 F)) = p → ClassGroup.mk0 J ∈ tested q := by
    intro J h
    rcases h with h | h
    · have he : J = 1 := by
        apply Subtype.ext
        rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_eq_one_iff.mp h]
      rw [he, map_one]
      exact (tested q).one_mem
    · exact ht J h
  obtain ⟨J,h⟩ := hi
  have hn : Ideal.absNorm (I : Ideal (𝓞 F)) * Ideal.absNorm J = p ^ 3 := by
    rw [← map_mul, ← h, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hd]
  rcases small_factor hp hn with hI | hJ
  · exact hs I hI
  · have hne : J ≠ 0 := by
      intro hz
      rw [hz, map_zero, mul_zero] at hn
      exact (pow_ne_zero 3 hp.ne_zero) hn.symm
    let J' : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hne⟩
    exact complement (J := J') (a := (p : 𝓞 F)) (Nat.cast_ne_zero.mpr hp.ne_zero)
      h.symm (hs J' hJ)

/-- Check all nonzero integral ideals of rational prime norm at most B. -/
def Test (q : ClassGroup (𝓞 F)) (B : ℕ) : Prop :=
  ∀ I : (Ideal (𝓞 F))⁰, (Ideal.absNorm (I : Ideal (𝓞 F))).Prime →
    Ideal.absNorm (I : Ideal (𝓞 F)) ≤ B → ClassGroup.mk0 I ∈ tested q

/-- If N(P) = pⁿ ≤ B and n is positive, then p itself is in range.
This also handles the cases N(P) = p² and N(P) = p³. -/
theorem primes_of_test (hd : Module.finrank ℚ F = 3) (ht : Test q B) :
    PrimeTest q B := by
  intro P hP
  obtain ⟨hp,hb⟩ := mem_primes.mp hP
  have : (P : Ideal (𝓞 F)).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨r,n,hn,hm,hr,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P : Ideal (𝓞 F))
  have hu : r ≤ B := (Nat.le_self_pow hn.ne' r).trans (he ▸ hb)
  refine mem_tested.mp (divisor_test hd hr ?_ P ?_)
  · intro J hj
    exact ht J (hj.symm ▸ hr) (hj.symm ▸ hu)
  · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)

/-- The converse only uses the primality of an ideal of prime norm. -/
theorem test_of_primes (ht : PrimeTest q B) : Test q B := by
  intro I hp hb
  exact mem_tested.mpr (ht I (mem_primes.mpr ⟨Ideal.isPrime_of_irreducible_absNorm hp,hb⟩))

theorem test_iff (hd : Module.finrank ℚ F = 3) :
    PrimeTest q B ↔ Test q B :=
  ⟨test_of_primes, primes_of_test hd⟩

end CubicTest

open MO239499.At337.Cubic MO239499.At337.PrimeClass

/-- The entire class group is covered exactly when the prime-norm checks pass. -/
theorem cover_iff : Covers dClass ↔ Test dClass 118456 :=
  Minkowski.finite_test.trans (test_iff finrank_three)

/-- The ideal-level bound now requires only the prime-norm tests. -/
theorem combined_bound (ht : Test dClass 118456) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 K))) ≤ 4 :=
  combined (cover_iff.mpr ht)

/-- An interface with the hypothesis expanded for later certificates. -/
theorem explicit_bound
    (ht : ∀ I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K))).Prime →
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 118456 →
      IsSquare (ClassGroup.mk0 I) ∨ IsSquare (ClassGroup.mk0 I * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup (𝓞 K))) ≤ 4 := by
  rw [Nat.card_prod]
  exact combined_bound ht

end MO239499.At337.PrimeNorm

end
end

-- RootTest337.lean
section

/-!
# MO 239499 · A cubic root for each ideal of prime norm at (1,337)

Alienchisel · 30 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt Alienchisel’s RootTest49 (following Certified731) to the full ring
from Basis337. Split337 supplies the norm and separates the residues.
No unramifiedness or simple-root assumption is required.

The equivalence indexes the tests by canonical residues. Checking the
classes of the corresponding ideals is a separate hypothesis.
-/

noncomputable section
namespace MO239499.At337.RootTest
open scoped NumberField nonZeroDivisors
open MO239499.At337.Cubic
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.Split (linear linear_data linear_ne)
local notation "O" => 𝓞 K

variable {p r s B : ℕ} {I : Ideal O}

/-- An equality of natural remainders avoids truncated subtraction. -/
def Root (p r : ℕ) : Prop := (r^3 + 177274290) % p = (596392*r) % p

theorem root_iff (p r : ℕ) : cubic (r : ZMod p) = 0 ↔ Root p r := by
  have hc : cubic (r : ZMod p) =
      ((r^3 + 177274290 : ℕ) : ZMod p) - ((596392*r : ℕ) : ZMod p) := by
    unfold cubic
    push_cast
    ring
  rw [hc, sub_eq_zero, Root, ← ZMod.natCast_eq_natCast_iff']

/-- The nonzero ideal (p, w − r), defined even before the root test. -/
def row (hp : p.Prime) (r : ℕ) : (Ideal O)⁰ :=
  ⟨linear p r, mem_nonZeroDivisors_of_ne_zero (by
    intro hz
    have hm : (p : O) ∈ linear p r := Ideal.subset_span (Set.mem_insert _ _)
    rw [hz] at hm
    exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : O) ≠ 0) hm)⟩

theorem norm_linear (hp : p.Prime) (hr : Root p r) :
    Ideal.absNorm (linear p r) = p := by
  let : Fact p.Prime := ⟨hp⟩
  exact (linear_data ((root_iff p r).mpr hr)).2

/-- Distinct canonical roots always give distinct ideals. -/
theorem canonical (hp : p.Prime) (hr : r < p) (hs : s < p)
    (hc : Root p r) (he : linear p r = linear p s) : r = s := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (r : ZMod p) = (s : ZMod p) := by
    by_contra hne
    exact linear_ne ((root_iff _ _).mpr hc) hne he
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h

/-- The image of w determines the kernel of any map to the prime field. -/
theorem ker_linear [Fact p.Prime] (φ : O →+* ZMod p) (hr : (r : ZMod p) = φ w) :
    RingHom.ker φ = linear p r := by
  have : (RingHom.ker φ).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    ext z
    rw [Ideal.mem_span_singleton, Ideal.mem_under, RingHom.mem_ker,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  apply Regular.eq_span_of_residue (p := p) (r := r)
  rw [RingHom.mem_ker, map_sub, map_natCast, hr, sub_self]

/-- Every ideal of norm p comes from exactly one residue in [0,p). -/
theorem prime_norm_iff (hp : p.Prime) (I : Ideal O) :
    Ideal.absNorm I = p ↔ ∃! r : ℕ, r < p ∧ Root p r ∧ I = linear p r := by
  constructor
  · intro hn
    let : Fact p.Prime := ⟨hp⟩
    have : Finite (O ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (hn.symm ▸ hp.ne_zero)
    let : Fintype (O ⧸ I) := Fintype.ofFinite (O ⧸ I)
    have hc : Fintype.card (O ⧸ I) = p := by
      rw [← Nat.card_eq_fintype_card]
      exact hn
    let e := (ZMod.ringEquivOfPrime (O ⧸ I) hp hc).symm
    let φ := e.toRingHom.comp (Ideal.Quotient.mk I)
    let t := (φ w).val
    have ht : t < p := ZMod.val_lt _
    have hw : (t : ZMod p) = φ w := ZMod.natCast_zmod_val _
    have hr : Root p t := by
      rw [← root_iff, hw, ← map_cubic, w_root, map_zero]
    have he : I = linear p t := by
      have hk := ker_linear φ hw
      unfold φ at hk
      rw [RingHom.ker_comp_of_injective _ (show Function.Injective e.toRingHom from e.injective),
        Ideal.mk_ker] at hk
      exact hk
    refine ⟨t, ⟨ht, hr, he⟩, ?_⟩
    rintro u ⟨hu, hroot, heq⟩
    exact canonical hp hu ht hroot (heq.symm.trans he)
  · rintro ⟨t, ⟨_, hr, rfl⟩, _⟩
    exact norm_linear hp hr

/-- Check every root once, with the bound on p inclusive. -/
def Test (q : ClassGroup O) (B : ℕ) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≤ B → ∀ r : ℕ, r < p → Root p r →
    ClassGroup.mk0 (row hp r) ∈ tested q

variable {q : ClassGroup O}

theorem roots_of_ideals (ht : PrimeNorm.Test q B) : Test q B := by
  intro p hp hb r _ hr
  have hn : Ideal.absNorm ((row hp r) : Ideal O) = p := norm_linear hp hr
  exact ht (row hp r) (hn.symm ▸ hp) (hn.symm ▸ hb)

theorem ideals_of_roots (ht : Test q B) : PrimeNorm.Test q B := by
  intro J hp hb
  obtain ⟨t, ⟨hlt,hr,he⟩, _⟩ := (prime_norm_iff hp (J : Ideal O)).mp rfl
  have ht' := ht _ hp hb t hlt hr
  have e : row hp t = J := Subtype.ext he.symm
  rwa [e] at ht'

theorem test_iff : PrimeNorm.Test q B ↔ Test q B :=
  ⟨roots_of_ideals, ideals_of_roots⟩

/-- The global cover for (1,337) is equivalent to this finite root test. -/
theorem cover_iff : Covers dClass ↔ Test dClass 118456 :=
  PrimeNorm.cover_iff.trans test_iff

/-- Direct comparison of the global class condition with the bounded
natural-number test. Repeated roots need only one row per residue. -/
theorem cover_iff_explicit :
    (∀ c : ClassGroup O, IsSquare c ∨ IsSquare (c * dClass)) ↔
    ∀ (p : ℕ) (hp : p.Prime), p ≤ 118456 → ∀ r : ℕ, r < p →
      (r^3 + 177274290) % p = (596392*r) % p →
      IsSquare (ClassGroup.mk0 (row hp r)) ∨
        IsSquare (ClassGroup.mk0 (row hp r) * dClass) :=
  cover_iff

theorem combined_bound (ht : Test dClass 118456) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup O)) ≤ 4 :=
  combined (cover_iff.mpr ht)

/-- Expanded interface for a later certificate covering every (p,r). -/
theorem explicit_bound
    (ht : ∀ (p : ℕ) (hp : p.Prime), p ≤ 118456 → ∀ r : ℕ, r < p →
      (r^3 + 177274290) % p = (596392*r) % p →
      IsSquare (ClassGroup.mk0 (row hp r)) ∨
        IsSquare (ClassGroup.mk0 (row hp r) * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup O)) ≤ 4 := by
  rw [Nat.card_prod]
  exact combined_bound ht

end MO239499.At337.RootTest

end
end

-- AtTwoThree337.lean
section

/-!
# MO 239499 · Class tests above 2 and 3 for (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt AtTwoThree49 at 2 (following marcusbuffett's span argument in PR 4202).
At 3, use PrimeClass337.DB and a single generator found with PARI/GP.
The proof checks the generator in the full integer ring using the power basis.
It does not assume a class number or a certificate from PARI.
-/

noncomputable section
namespace MO239499.At337.AtTwoThree
open scoped NumberField nonZeroDivisors
open MO239499.At337.Cubic MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.RootTest (Root row norm_linear)
open MO239499.At337.Split (linear)
open MO239499.At337.PrimeClass (D dClass eq_of_norm)
local notation "O" => 𝓞 K

theorem common_mul (I J L : Ideal O) : (I ⊔ J) * (I ⊔ L) ≤ I ⊔ J * L := by
  rw [Ideal.sup_mul, Ideal.mul_sup J]
  exact sup_le (Ideal.mul_le_left.trans le_sup_left)
    (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

/-- A split cubic, allowing repeated roots. -/
theorem triple {p r s t : ℕ} (hp : p.Prime) (hr : Root p r) (hs : Root p s)
    (ht : Root p t) (hd : (p : O) ∣ (w - r) * (w - s) * (w - t)) :
    linear p r * linear p s * linear p t = Ideal.span {(p : O)} := by
  apply eq_of_norm
  · simp only [linear, Ideal.span_insert]
    refine (Ideal.mul_mono (common_mul _ _ _) le_rfl).trans ?_
    refine (common_mul _ _ _).trans (sup_le le_rfl ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact hd
  · rw [map_mul, map_mul, norm_linear hp hr, norm_linear hp hs, norm_linear hp ht,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, finrank_three]
    ring
  · rw [Ideal.absNorm_span_natCast]
    exact pow_pos hp.pos _

theorem root_two : Root 2 0 := by unfold Root; decide +kernel

theorem roots_three : Root 3 0 ∧ Root 3 1 ∧ Root 3 2 := by
  unfold Root
  decide +kernel

/-- The factor at 2 is totally ramified. -/
theorem cube_two : (linear 2 0)^3 = Ideal.span {(2 : O)} := by
  have hd : (2 : O) ∣ w * w * w := by
    refine ⟨298196*w - 88637145, ?_⟩
    have hw := w_root
    unfold cubic at hw
    linear_combination hw
  rw [show (linear 2 0)^3 = linear 2 0 * linear 2 0 * linear 2 0 by ring]
  simpa using triple Nat.prime_two root_two root_two root_two (by simpa using hd)

/-- The integer norm in the power basis, with no field coercions left. -/
theorem norm_ev (a b c : ℤ) :
    Algebra.norm ℤ (ev (a,b,c) w) = normForm a b c := by
  simpa only [Int.cast_id] using norm_of_basis ℤ intBasis intBasis_apply w_root a b c

/-- A residue check at r proves ideal membership. -/
theorem mem_linear (p r : ℕ) (a b c : ℤ)
    (h : (p : ℤ) ∣ a + b*r + c*r^2) :
    ev (a,b,c) w ∈ linear p r := by
  obtain ⟨k,hk⟩ := h
  rw [linear, Ideal.mem_span_pair]
  refine ⟨(k : O), (b : O) + c*(w + r), ?_⟩
  have he := congrArg (fun z : ℤ => (z : O)) hk
  simp only [ev]
  push_cast at he
  linear_combination -he

/-- A generator of (3,w−2), in increasing order of powers of w. -/
def coeffs : Vec :=
  (78775229350665629847088922621339109104411196143755487409500788083501595379847259473977552531216339362333965628309657756061,
   -88398441930546682770889693500811722136086665601372211900116557708166767740539310535021344733215996795143890766468519586,
   -198195717386019331810609843127647469143376674442258024808762183688674884231410312128818536517566639539970899916597737)

def z : O := ev coeffs w

theorem norm_z : Algebra.norm ℤ z = -3 := by
  rw [z, coeffs, norm_ev]
  decide +kernel

theorem mem_z : z ∈ linear 3 2 := by
  apply mem_linear 3 2 coeffs.1 coeffs.2.1 coeffs.2.2
  decide +kernel

/-- Containment is equality because the index on each side is three. -/
theorem principal_two_mod_three : linear 3 2 = Ideal.span {z} := by
  symm
  apply eq_of_norm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact mem_z
  · rw [Ideal.absNorm_span_singleton, norm_z, norm_linear Nat.prime_three roots_three.2.2]
    decide
  · rw [norm_linear Nat.prime_three roots_three.2.2]
    decide

abbrev T : (Ideal O)⁰ := row Nat.prime_two 0
abbrev P (i : ℕ) : (Ideal O)⁰ := row Nat.prime_three i

def Pass (I : (Ideal O)⁰) : Prop := ClassGroup.mk0 I ∈ tested dClass

theorem two_square : IsSquare (ClassGroup.mk0 T) := by
  have hc : ClassGroup.mk0 (T^3) = 1 := by
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    exact (Submodule.isPrincipal_iff _).mpr ⟨2, cube_two⟩
  rw [map_pow] at hc
  refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 T ^ 2, ?_⟩
  rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hc, one_mul]

theorem pass_two : Pass T := mem_tested.mpr (Or.inl two_square)

/-- At p = 3, the distinguished residue 448 reduces to 1. -/
theorem one_eq : linear 3 1 = D := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : D.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
    (Distinguished.place_data Split.data_three.mem).1.2
  symm
  apply Regular.eq_span_of_residue (p := 3) (r := 1)
  rw [D, Distinguished.place, Ideal.mem_span_pair]
  refine ⟨149, 1, ?_⟩
  norm_num
  ring

theorem class_one : ClassGroup.mk0 (P 1) = dClass := by
  have he : P 1 = ⟨D, mem_nonZeroDivisors_of_ne_zero PrimeClass.D_ne_zero⟩ :=
    Subtype.ext one_eq
  rw [he]
  rfl

theorem class_last : ClassGroup.mk0 (P 2) = 1 := by
  apply (ClassGroup.mk0_eq_one_iff _).mpr
  exact (Submodule.isPrincipal_iff _).mpr ⟨z, principal_two_mod_three⟩

/-- The product formula for the three factors over 3 now determines [P₀]. -/
theorem class_zero : ClassGroup.mk0 (P 0) * dClass = 1 := by
  have he : MixedClass.threeClass = ClassGroup.mk0 (P 0 * P 2) := rfl
  have hm := PrimeClass.classes_mul
  rw [he, map_mul, class_last, mul_one, mul_comm] at hm
  exact hm

theorem pass_zero : Pass (P 0) := by
  refine mem_tested.mpr (Or.inr ?_)
  rw [class_zero]
  exact ⟨1, (one_mul _).symm⟩

theorem pass_one : Pass (P 1) := by
  refine mem_tested.mpr (Or.inr ?_)
  rw [class_one, ← pow_two]
  exact IsSquare.sq _

theorem pass_last : Pass (P 2) := by
  rw [Pass, class_last]
  exact (tested dClass).one_mem

/-- All four canonical rows at the first two primes. -/
theorem through_three : RootTest.Test dClass 3 := by
  intro p hp hb r hr hc
  have hlo := hp.two_le
  rcases show p = 2 ∨ p = 3 by omega with rfl | rfl
  · rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
    · exact pass_two
    · exact False.elim ((by unfold Root; decide +kernel : ¬ Root 2 1) hc)
  · rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl | rfl | rfl
    · exact pass_zero
    · exact pass_one
    · exact pass_last

/-- Remaining certificates, with both endpoints included. -/
def Remaining : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p → p ≤ 118456 → ∀ r : ℕ, r < p →
    Root p r → Pass (row hp r)

theorem cover_iff : Covers dClass ↔ Remaining := by
  rw [RootTest.cover_iff]
  constructor
  · exact fun ht p hp _ hb r hr hc => ht p hp hb r hr hc
  · intro ht p hp hb r hr hc
    by_cases h : p ≤ 3
    · exact through_three p hp h r hr hc
    · have h4 : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
      exact ht p hp (by omega) hb r hr hc

theorem combined_bound (ht : Remaining) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup O)) ≤ 4 :=
  combined (cover_iff.mpr ht)

theorem explicit_bound
    (ht : ∀ (p : ℕ) (hp : p.Prime), 5 ≤ p → p ≤ 118456 → ∀ r : ℕ, r < p →
      (r^3 + 177274290) % p = (596392*r) % p →
      IsSquare (ClassGroup.mk0 (row hp r)) ∨
        IsSquare (ClassGroup.mk0 (row hp r) * dClass)) :
    Nat.card (Attained × SqKernel (ClassGroup O)) ≤ 4 := by
  rw [Nat.card_prod]
  exact combined_bound ht

end MO239499.At337.AtTwoThree

end
end

-- RowCertificate337.lean
section

/-!
# MO 239499 · A class certificate for an arbitrary root at (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt RowCertificate49 and AtTwoThree49 to the six tested ideals here.
Every auxiliary norm divides 2 · 3, including the norm 6 used at p = 5.
As in CubeTable731, the finite check
involves only integers. No class number or external table is assumed.
-/

noncomputable section
namespace MO239499.At337.RowCertificate
open scoped NumberField nonZeroDivisors
open MO239499.At337.Cubic MO239499.At337.AtTwoThree
open MO239499.At337.RootTest (Root row norm_linear)
open MO239499.At337.Split (linear)
open MO239499.At337.SmallPrimes
open MO239499.At337.PrimeClass (dClass eq_of_norm)
local notation "O" => 𝓞 K

/-- Concrete Bezout coefficients show the two ideals are comaximal. -/
theorem comaximal {I J : Ideal O} {x y : O} (hx : x ∈ I) (hy : y ∈ J)
    (u v : O) (he : u*x + v*y = 1) : I ⊔ J = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← he]
  exact (I ⊔ J : Ideal O).add_mem
    ((show I ≤ I ⊔ J from le_sup_left) (I.mul_mem_left u hx))
    ((show J ≤ I ⊔ J from le_sup_right) (J.mul_mem_left v hy))

/-- Membership in two comaximal ideals plus the exact norm proves a generator. -/
theorem generator {I J : Ideal O} {z : O} (hc : I ⊔ J = ⊤)
    (hi : z ∈ I) (hj : z ∈ J)
    (hn : (Algebra.norm ℤ z).natAbs = Ideal.absNorm I * Ideal.absNorm J)
    (hz : 0 < (Algebra.norm ℤ z).natAbs) :
    I * J = Ideal.span {z} := by
  symm
  apply eq_of_norm
  · rw [Ideal.mul_eq_inf_of_coprime hc, Ideal.span_singleton_le_iff_mem]
    exact ⟨hi,hj⟩
  · rw [Ideal.absNorm_span_singleton, map_mul, hn]
  · rw [map_mul, ← hn]
    exact hz

theorem rational_mem (p r : ℕ) : (p : O) ∈ linear p r :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem pass_mul {I J : (Ideal O)⁰} (hi : Pass I) (hj : Pass J) : Pass (I * J) := by
  rw [Pass, map_mul]
  exact (tested dClass).mul_mem hi hj

/-- A product generator and a tested complement certify the other factor. -/
theorem pass_of_product (I J : (Ideal O)⁰) {z : O}
    (he : (I : Ideal O) * (J : Ideal O) = Ideal.span {z}) (hj : Pass J) :
    Pass I := by
  have hz : z ≠ 0 := by
    intro h
    have hne := mul_ne_zero (nonZeroDivisors.coe_ne_zero I) (nonZeroDivisors.coe_ne_zero J)
    exact hne (he.trans (Ideal.span_singleton_eq_bot.mpr h))
  exact PrimeNorm.complement (I := I) (J := J) hz he hj

/-- Zero-based order of the six auxiliary ideals. -/
def supplement : Fin 6 → (Ideal O)⁰ := ![1, P 2, P 1, P 0, T, T * P 2]

def weight : Fin 6 → ℕ := ![1, 3, 3, 3, 2, 6]

/-- For TP₂, evaluation at 2 modulo 6 handles the factors at 2 and 3. -/
def place : Fin 6 → ℕ := ![0, 2, 1, 0, 0, 2]

def value (r : ℕ) (a b c : ℤ) : ℤ := a + b*r + c*(r:ℤ)^2

/-- Both ideal memberships and the required absolute norm. -/
def valid (p r : ℕ) (i : Fin 6) (a b c : ℤ) : Bool :=
  decide ((p:ℤ) ∣ value r a b c ∧ (weight i:ℤ) ∣ value (place i) a b c ∧
    (normForm a b c).natAbs = p * weight i)

variable {p r : ℕ} {a b c : ℤ}

theorem supplement_pass (i : Fin 6) : Pass (supplement i) := by
  fin_cases i
  · change Pass 1
    rw [Pass, map_one]
    exact (tested dClass).one_mem
  · exact pass_last
  · exact pass_one
  · exact pass_zero
  · exact pass_two
  · exact pass_mul pass_two pass_last

theorem supplement_norm (i : Fin 6) :
    Ideal.absNorm (supplement i : Ideal O) = weight i := by
  fin_cases i
  · exact map_one (Ideal.absNorm : Ideal O →*₀ ℕ)
  · exact norm_linear Nat.prime_three roots_three.2.2
  · exact norm_linear Nat.prime_three roots_three.2.1
  · exact norm_linear Nat.prime_three roots_three.1
  · exact norm_linear Nat.prime_two root_two
  · change Ideal.absNorm (linear 2 0 * linear 3 2) = 6
    rw [map_mul, norm_linear Nat.prime_two root_two,
      norm_linear Nat.prime_three roots_three.2.2]

/-- The largest weight exceeds 5, but all prime factors of each weight
are strictly smaller than every prime in the remaining interval. -/
theorem weight_coprime (hp : p.Prime) (h5 : 5 ≤ p) (i : Fin 6) :
    Nat.Coprime p (weight i) := by
  have hw : weight i ∣ 2 * 3 := by fin_cases i <;> decide +kernel
  rw [hp.coprime_iff_not_dvd]
  intro hd
  rcases hp.dvd_mul.mp (dvd_trans hd hw) with h2 | h3
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) h2
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p) h3

theorem membership (h : (p:ℤ) ∣ value r a b c) :
    ev (a,b,c) w ∈ linear p r :=
  AtTwoThree.mem_linear p r a b c h

/-- The norm itself belongs to each ideal, so coprime norms suffice. -/
theorem coprime_norms (I J : Ideal O)
    (h : Nat.Coprime (Ideal.absNorm I) (Ideal.absNorm J)) :
    I ⊔ J = ⊤ := by
  obtain ⟨u,v,hv⟩ := h.isCoprime
  apply comaximal (Ideal.absNorm_mem I) (Ideal.absNorm_mem J) (u:O) (v:O)
  have he := congrArg (fun t : ℤ => (t:O)) hv
  push_cast at he
  exact he

/-- For the last column, the two congruences follow from one test modulo six. -/
theorem mem_supplement (i : Fin 6) (h : (weight i:ℤ) ∣ value (place i) a b c) :
    ev (a,b,c) w ∈ (supplement i : Ideal O) := by
  fin_cases i
  · change ev (a,b,c) w ∈ (1 : Ideal O)
    rw [Ideal.one_eq_top]
    trivial
  · exact membership (p := 3) (r := 2) h
  · exact membership (p := 3) (r := 1) h
  · exact membership (p := 3) (r := 0) h
  · exact membership (p := 2) (r := 0) h
  · change ev (a,b,c) w ∈ linear 2 0 * linear 3 2
    change (6:ℤ) ∣ value 2 a b c at h
    rw [Ideal.mul_eq_inf_of_coprime
      (comaximal (rational_mem 2 0) (rational_mem 3 2) (-1) 1 (by norm_num))]
    refine ⟨membership ?_, membership (dvd_trans (by decide : (3:ℤ) ∣ 6) h)⟩
    obtain ⟨d,hd⟩ := h
    refine ⟨3*d - b - 2*c, ?_⟩
    norm_num [value] at hd ⊢
    linear_combination hd

/-- Arithmetic data alone establish the exact ideal product for any root. -/
theorem product (hp : p.Prime) (h5 : 5 ≤ p) (hr : Root p r)
    (i : Fin 6) (a b c : ℤ) (hv : valid p r i a b c = true) :
    linear p r * (supplement i : Ideal O) = Ideal.span {ev (a,b,c) w} := by
  rw [valid, decide_eq_true_eq] at hv
  obtain ⟨hi,hj,hn⟩ := hv
  have hpos : 0 < weight i := by fin_cases i <;> decide +kernel
  apply generator _ (membership hi) (mem_supplement i hj)
  · rw [norm_ev, hn, norm_linear hp hr, supplement_norm]
  · rw [norm_ev, hn]
    exact Nat.mul_pos hp.pos hpos
  · apply coprime_norms
    rw [norm_linear hp hr, supplement_norm]
    exact weight_coprime hp h5 i

/-- One checked witness proves the required class test. -/
theorem certify (hp : p.Prime) (h5 : 5 ≤ p) (hr : Root p r)
    (i : Fin 6) (a b c : ℤ) (hv : valid p r i a b c = true) :
    Pass (row hp r) :=
  pass_of_product (row hp r) (supplement i) (product hp h5 hr i a b c hv) (supplement_pass i)

end MO239499.At337.RowCertificate

end
end

-- RootInterval337.lean
section

/-!
# MO 239499 · An interval of root certificates at (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt RootInterval49 and its sieve from CubeTable731 to inclusive intervals. Keep exhaustive
coverage independent of the generator checks, so each can be profiled
and verified separately. The sieve needs only to retain every prime.
-/

noncomputable section
namespace MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root row)
open MO239499.At337.AtTwoThree (Pass)
open MO239499.At337.RowCertificate (valid certify)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.PrimeClass (dClass)

structure Witness where
  p : ℕ
  r : ℕ
  i : Fin 6
  a : ℤ
  b : ℤ
  c : ℤ

def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def sieve (p : ℕ) : Bool :=
  divisors.all fun d => d == p || p % d != 0

def isRoot (p r : ℕ) : Bool := (r^3 + 177274290) % p == (596392*r) % p

def matchesKey (p r : ℕ) (z : Witness) : Bool := z.p == p && z.r == r

def coveredAt (xs : List Witness) (p : ℕ) : Bool :=
  !sieve p || (List.range p).all fun r => !isRoot p r || xs.any (matchesKey p r)

/-- Every required key occurs. This does not inspect any generator. -/
def covered (lo hi : ℕ) (xs : List Witness) : Bool :=
  (List.range' lo (hi + 1 - lo)).all (coveredAt xs)

/-- Verify each generator just once. -/
def certificates (xs : List Witness) : Bool :=
  xs.all fun z => valid z.p z.r z.i z.a z.b z.c

/-- No prime is lost, regardless of how many trial divisors are used. -/
theorem prime_kept {p : ℕ} (hp : p.Prime) : sieve p = true := by
  have htwo : divisors.all (fun d => decide (2 ≤ d)) = true := by decide +kernel
  rw [sieve, List.all_eq_true]
  intro d hd
  have h2 : 2 ≤ d := of_decide_eq_true (List.all_eq_true.mp htwo d hd)
  by_cases he : d = p
  · simp [he]
  · have ht : p % d ≠ 0 := fun h =>
      he ((Nat.dvd_prime_two_le hp h2).mp (Nat.dvd_of_mod_eq_zero h))
    simp [ht]

/-- The inclusive scan forces at least one matching record at each root. -/
theorem find_witness {lo hi p r : ℕ} {xs : List Witness}
    (hc : covered lo hi xs = true) (hp : p.Prime)
    (hl : lo ≤ p) (hu : p ≤ hi) (hr : r < p) (ht : Root p r) :
    ∃ z ∈ xs, z.p = p ∧ z.r = r := by
  have hm : p ∈ List.range' lo (hi + 1 - lo) := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc p hm
  rw [coveredAt, prime_kept hp, Bool.not_true, Bool.false_or] at h
  have hk := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  have hx : isRoot p r = true := by simpa only [isRoot, beq_iff_eq, Root] using ht
  rw [hx, Bool.not_true, Bool.false_or, List.any_eq_true] at hk
  simpa only [matchesKey, Bool.and_eq_true, beq_iff_eq] using hk

/-- An interval test, with both endpoints included. -/
def Interval (lo hi : ℕ) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), lo ≤ p → p ≤ hi → ∀ r : ℕ, r < p →
    Root p r → Pass (row hp r)

/-- Separation of the two Boolean checks keeps repeated class computations
out of the exhaustive search. -/
theorem of_checks {lo hi : ℕ} {xs : List Witness}
    (h5 : 5 ≤ lo) (hc : covered lo hi xs = true) (hv : certificates xs = true) :
    Interval lo hi := by
  intro p hp hl hu r hr ht
  obtain ⟨z,hz,hp',hr'⟩ := find_witness hc hp hl hu hr ht
  have h := List.all_eq_true.mp hv z hz
  change valid z.p z.r z.i z.a z.b z.c = true at h
  rw [hp', hr'] at h
  exact certify hp (h5.trans hl) ht z.i z.a z.b z.c h

/-- Append the next interval to an initial segment that is already proved. -/
theorem extend {b hi : ℕ} (first : RootTest.Test dClass b)
    (nextBlock : Interval (b+1) hi) : RootTest.Test dClass hi := by
  intro p hp hu r hr ht
  by_cases h : p ≤ b
  · exact first p hp h r hr ht
  · exact nextBlock p hp (Nat.lt_of_not_ge h) hu r hr ht

/-- Drop a proved initial segment from the outstanding class test. -/
theorem tail_iff {b : ℕ} (first : RootTest.Test dClass b) :
    Covers dClass ↔ Interval (b+1) 118456 := by
  rw [RootTest.cover_iff]
  constructor
  · exact fun h p hp _ hu r hr ht => h p hp hu r hr ht
  · exact extend first

end MO239499.At337.RootInterval

end
end

-- Through73At337.lean
section

/-!
# MO 239499 · All prime norms through 73 at (1,337)

Alienchisel · 31 December 2026 UTC. The 15 generators were found by PARI/GP.
Adapt the two checks in Through73At49.
Lean checks the integer equalities and exhaustive coverage independently.
No external search result, prime list or root count is assumed.
-/

noncomputable section
namespace MO239499.At337.Through73
open scoped NumberField
open MO239499.At337.RootTest (Root row)
open MO239499.At337.AtTwoThree (Pass)
open MO239499.At337.RowCertificate (certify)
open MO239499.At337.RootInterval
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound
open MO239499.At337.PrimeClass (dClass)

def rows : List Witness := [
  ⟨5, 0, 5, -3687606802359170, 4132559770745, 9271692043⟩,
  ⟨7, 2, 4, 836452304814301669987803821866110958518899782, -938633642888583949307707174211270348062751, -2104484696247463522070053665748638729250⟩,
  ⟨13, 3, 2, 448311561688232302783, -503077476003127273, -1127936183903037⟩,
  ⟨17, 11, 3, -6956930534723077169222299009922903401429519040146359307132072791174180896607205648847508536594930221245785770602300028223999418588441, 7806791867923245673910753476709351073305676040752109641697392150268423495850383167874841348676500455899499633503630662731880676079, 17503393509605726985060674691261257732492186384860508855818106018403198969415278059640972610573282747942781682765285144394841661⟩,
  ⟨23, 2, 3, -2678914061366323032836885330133267241714703254693894905975843134546806325161578646756877832867, 3002156431700628094425065040649400892989381936986164549682890795397449591712797647811303136, 6735551678329869322291547455461873491462026358080037789024255418167280302632776423578466⟩,
  ⟨31, 3, 1, -6356217234339125287511294460740486032109927, 7016609652069740536624068054220997292620, 16220251969168833405667281247434261019⟩,
  ⟨37, 18, 5, -41455024793117565044444253303411594055448981126, 46519186705139202821403944266400545129797293, 104299390123676341324543310744155364465080⟩,
  ⟨43, 36, 3, 3953767208528561082871188427952226330599088459827806074231270210922736324482412425350133313314687657241011841706651, -4436760944664370228640798259629254729761740044331444932844580023582245317603516681521735124809862102484889705551, -9947539787962748411609343685274841285074328635239630106316420917871193303235014571162524810387329770545286316⟩,
  ⟨47, 4, 5, -109383129391782632306184310186478376127647642199678, 122581485594799683298760581896480759132478265827, 275020289519861720064031089978995414557802723⟩,
  ⟨53, 10, 4, 3707433961454448702707382690557906, -4154779308899905886458007031665, -9321543158661621600929151896⟩,
  ⟨59, 22, 1, -1574346239, 1766669, 3961⟩,
  ⟨61, 1, 3, -8835951749076962810866847472127704413771022558633135457895148666760832274021542335537887269088692365810101690063898536369967051423265940485363211560051378007, 9915355042825937954083874846305289867437200048004016733064718758458047501585588206044287589275780976709619901625284091563538905307003580274688423340431925, 22230945058895767493076473151754526591343287549943609105033752220486539604460112123607841010209672762864760689095787728895841778513755377767922289770344⟩,
  ⟨67, 31, 3, 51008763541307932489042262818175803268046393, -57240013885369860581478531468015372103814, -128336262126768776835290873157559555965⟩,
  ⟨71, 60, 3, -63027434170815004630954308348154821, 70632432595838148283182620534511, 158468890858536727558055657764⟩,
  ⟨73, 58, 3, 325455784788703601581173788510096017497908209404612567657889336749, -365213589725481600882217510563854465836668957311720788785656093, -818835353134798421796000219168574434667931036861758756436478⟩]

/-- The largest coefficient in the chosen table has 157 digits.
This standalone example checks primality, range and the root as well. -/
theorem at61 :
    ∃ hp : Nat.Prime 61, 5 ≤ (61 : ℕ) ∧ (61 : ℕ) ≤ 73 ∧ (1 : ℕ) < 61 ∧
      Root 61 1 ∧ Pass (row hp 1) := by
  have hp : Nat.Prime 61 := by norm_num
  have hr : Root 61 1 := by unfold Root; decide +kernel
  refine ⟨hp, by decide, by decide, by decide, hr, ?_⟩
  exact certify hp (by decide) hr 3
    (-8835951749076962810866847472127704413771022558633135457895148666760832274021542335537887269088692365810101690063898536369967051423265940485363211560051378007)
    9915355042825937954083874846305289867437200048004016733064718758458047501585588206044287589275780976709619901625284091563538905307003580274688423340431925
    22230945058895767493076473151754526591343287549943609105033752220486539604460112123607841010209672762864760689095787728895841778513755377767922289770344
    (by decide +kernel)

/-- All roots of every prime in this interval occur in the table. -/
theorem all_roots : covered 5 73 rows = true := by decide +kernel

/-- All candidate generators meet the two residue tests and norm equality. -/
theorem all_certificates : certificates rows = true := by decide +kernel

theorem interval : Interval 5 73 :=
  of_checks (by decide) all_roots all_certificates

theorem through73 : RootTest.Test dClass 73 := by
  intro p hp hu r hr ht
  by_cases h : p ≤ 3
  · exact AtTwoThree.through_three p hp h r hr ht
  have h4 : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
  exact interval p hp (by omega) hu r hr ht

theorem ideals_through73 : PrimeNorm.Test dClass 73 :=
  RootTest.ideals_of_roots through73

theorem cover_iff : Covers dClass ↔ Interval 74 118456 :=
  tail_iff through73

theorem combined_bound (h : Interval 74 118456) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  RootTest.combined_bound (extend through73 h)

end MO239499.At337.Through73

end
end

-- Quadratic337.lean
section

/-!
# MO 239499 · Certifying a unique root of the cubic for (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Use the prime-field interpretation in RootTest337 and prove the same
coverage predicate as RootInterval337 by a discriminant test.
-/

namespace MO239499.At337.Quadratic
open MO239499.At337.Cubic
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root root_iff)

variable {p r s : ℕ}

/-- Dividing by the known linear factor leaves a quadratic. -/
theorem factor {F : Type*} [CommRing F] {a : F} (ha : cubic a = 0) (x : F) :
    cubic x = (x - a) * (x^2 + a*x + (a^2 - 596392)) := by
  unfold cubic at ha ⊢
  linear_combination ha

/-- A different root forces a square discriminant by completing the square. -/
theorem square_of_second {F : Type*} [Field F] {a x : F}
    (ha : cubic a = 0) (hx : cubic x = 0) (hne : x ≠ a) :
    IsSquare (4 * 596392 - 3*a^2) := by
  rw [factor ha] at hx
  have h := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨2*x + a, ?_⟩
  linear_combination -4 * h

/-- Check a proposed representative of the discriminant using only naturals. -/
theorem discr_eq {d : ℕ} (he : (d + 3*r^2) % p = (4 * 596392) % p) :
    4 * 596392 - 3*(r : ZMod p)^2 = (d : ZMod p) := by
  rw [← ZMod.natCast_eq_natCast_iff'] at he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  exact sub_eq_iff_eq_add.mpr he.symm

/-- Euler's criterion turns a nontrivial remainder into the nonsquare test.
The calculation is on naturals. No exponentiation of a field element is
evaluated by the kernel. -/
theorem nonsquare (hp : p.Prime) (d : ℕ)
    (he : (d + 3*r^2) % p = (4 * 596392) % p)
    (hn : d % p ≠ 0 % p) (ht : d^(p/2) % p ≠ 1 % p) :
    ¬ IsSquare (4 * 596392 - 3*(r : ZMod p)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [discr_eq he]
  have hd : (d : ZMod p) ≠ 0 := by
    intro hz
    apply hn
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_zero]
    exact hz
  intro hs
  apply ht
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
  exact (ZMod.euler_criterion p hd).mp hs

/-- No second canonical residue is possible for a nonsquare discriminant. -/
theorem unique (hp : p.Prime) (hr : r < p) (ht : Root p r)
    (hd : ¬ IsSquare (4 * 596392 - 3*(r : ZMod p)^2))
    (hs : s < p) (hu : Root p s) : s = r := by
  let : Fact p.Prime := ⟨hp⟩
  have he : (s : ZMod p) = (r : ZMod p) := by
    by_contra hne
    exact hd (square_of_second ((root_iff p r).mpr ht) ((root_iff p s).mpr hu) hne)
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr] at he

/-- One occurrence of a unique root suffices for every residue at this p. -/
theorem at_prime {xs : List Witness}
    (hu : ∀ s : ℕ, s < p → Root p s → s = r)
    (hm : xs.any (matchesKey p r) = true) : coveredAt xs p = true := by
  rw [coveredAt, Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro s hs
  by_cases he : isRoot p s = true
  · have ht : Root p s := by simpa only [isRoot, beq_iff_eq, Root] using he
    rw [hu s (List.mem_range.mp hs) ht, hm, Bool.or_true]
  · simp [he]

/-- Transfer a proof at one modulus when it is the only sieve survivor. -/
theorem singleton {lo hi : ℕ} {xs : List Witness}
    (hf : (List.range' lo (hi + 1 - lo)).filter sieve = [p])
    (hc : coveredAt xs p = true) : covered lo hi xs = true := by
  rw [covered, List.all_eq_true]
  intro q hq
  by_cases hs : sieve q = true
  · have hm : q ∈ (List.range' lo (hi + 1 - lo)).filter sieve :=
      List.mem_filter.mpr ⟨hq, hs⟩
    rw [hf, List.mem_singleton] at hm
    rw [hm]
    exact hc
  · simp [coveredAt, hs]

end MO239499.At337.Quadratic

end

-- Unique337.lean
section

/-!
# MO 239499 · Unique root at the top prime, without enumerating residues

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Use the same generator as the earlier endpoint proof. No result from that
proof is imported. The polynomial arithmetic alone gives coverage here.
-/

noncomputable section
namespace MO239499.At337.Unique
open MO239499.At337.Cubic
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

def rows : List Witness := [
  ⟨118453, 77707, 1, 3530759276325432710274372318349, -15837728136631601992822315193, 17760599413583995636476552⟩]

theorem prime_top : Nat.Prime 118453 := by norm_num

theorem root_top : Root 118453 77707 := by unfold Root; decide +kernel

/-- The residual quadratic at this root has discriminant 18704. -/
theorem discr_check : (18704 + 3*77707^2) % 118453 = (4 * 596392) % 118453 := by
  decide +kernel

/-- Euler's exponent is 59226. The remainder is minus one. -/
theorem power_check : 18704^(118453/2) % 118453 = 118452 := by decide +kernel

theorem nonsquare :
    ¬ IsSquare (4 * 596392 - 3*((77707 : ℕ) : ZMod 118453)^2) := by
  apply Quadratic.nonsquare prime_top 18704 discr_check (by decide +kernel)
  intro h
  exact (by decide : (118452 : ℕ) ≠ 1 % 118453) (power_check.symm.trans h)

theorem unique_root (s : ℕ) (hs : s < 118453) (ht : Root 118453 s) : s = 77707 :=
  Quadratic.unique prime_top (by decide) root_top nonsquare hs ht

theorem survivors :
    (List.range' 118453 (118456 + 1 - 118453)).filter sieve = [118453] := by
  decide +kernel

/-- Same table, interval, sieve and predicate as in the direct scan. -/
theorem all_roots : covered 118453 118456 rows = true :=
  Quadratic.singleton (p := 118453) survivors
    (Quadratic.at_prime (p := 118453) (r := 77707) (xs := rows) unique_root (by decide +kernel))

/-- Explicit linear and quadratic factors, for comparison with the discriminant. -/
theorem factorization (x : ZMod 118453) :
    cubic x = (x - 77707) * (x^2 + 77707*x + 113594) := by
  have ha : cubic (77707 : ZMod 118453) = 0 := by
    simpa only [Nat.cast_ofNat] using (RootTest.root_iff 118453 77707).mpr root_top
  have hb : (77707 : ZMod 118453)^2 - 596392 = 113594 := by decide +kernel
  rw [Quadratic.factor ha, hb]

theorem discr_value : (77707 : ZMod 118453)^2 - 4*113594 = 18704 := by decide +kernel

theorem root_keys (p r : ℕ) :
    (p.Prime ∧ 118453 ≤ p ∧ p ≤ 118456 ∧ r < p ∧ Root p r) ↔
      p = 118453 ∧ r = 77707 := by
  constructor
  · rintro ⟨hp, hl, hu, hr, ht⟩
    have hm : p ∈ List.range' 118453 (118456 + 1 - 118453) := by
      rw [List.mem_range'_1]
      omega
    have hf := List.mem_filter.mpr ⟨hm, prime_kept hp⟩
    rw [survivors, List.mem_singleton] at hf
    subst p
    exact ⟨rfl, unique_root r hr ht⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨prime_top, by decide, by decide, by decide, root_top⟩

theorem all_certificates : certificates rows = true := by decide +kernel

theorem interval : Interval 118453 118456 :=
  of_checks (by decide) all_roots all_certificates

end MO239499.At337.Unique

end
end

-- ThreeLinear337.lean
section

/-!
# MO 239499 · Three linear factors at (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Use RootTest337's canonical residues and RootInterval337's witness keys.
An identity of cubics certifies all the roots, even if factors coincide.
-/

namespace MO239499.At337.ThreeLinear
open MO239499.At337.Cubic
open MO239499.At337.RootTest (Root root_iff)
open MO239499.At337.RootInterval

variable {p a b c r : ℕ}

/-- Three coefficient checks suffice for the polynomial identity. -/
theorem factor {R : Type*} [CommRing R] {u v w : R}
    (h₂ : u + v + w = 0) (h₁ : u*v + u*w + v*w + 596392 = 0)
    (h₀ : u*v*w + 177274290 = 0) (x : R) :
    cubic x = (x - u) * ((x - v) * (x - w)) := by
  unfold cubic
  linear_combination x^2 * h₂ - x * h₁ + h₀

/-- A factorization over the field gives the exact canonical roots. -/
theorem keys (hp : p.Prime) (ha : a < p) (hb : b < p) (hc : c < p)
    (hf : ∀ x : ZMod p, cubic x = (x - a) * ((x - b) * (x - c))) (hr : r < p) :
    Root p r ↔ r = a ∨ r = b ∨ r = c := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← root_iff, hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

/-- Match all three keys in the given table without traversing residues. -/
theorem cover_at {xs : List Witness}
    (hk : ∀ s : ℕ, s < p → (Root p s ↔ s = a ∨ s = b ∨ s = c))
    (ha : xs.any (matchesKey p a) = true) (hb : xs.any (matchesKey p b) = true)
    (hc : xs.any (matchesKey p c) = true) : coveredAt xs p = true := by
  rw [coveredAt, Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro s hs
  by_cases he : isRoot p s = true
  · have ht : Root p s := by simpa only [isRoot, beq_iff_eq, Root] using he
    rw [he, Bool.not_true, Bool.false_or]
    rcases (hk s (List.mem_range.mp hs)).mp ht with h | h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
    · exact h.symm ▸ hc
  · simp [he]

/-- The same predicate as an exhaustive check on a one-element interval. -/
theorem singleton {xs : List Witness} (h : coveredAt xs p = true) :
    covered p p xs = true := by
  have he : List.range' p (p + 1 - p) = [p] := by
    rw [show p + 1 - p = 1 by omega]
    rfl
  rw [covered, he, List.all_cons, h]
  rfl

end MO239499.At337.ThreeLinear

end

-- ThreeRoots337.lean
section

/-!
# MO 239499 · The three roots at 118399

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Build on the table in Pilot337. PARI/GP supplied the candidate generators.
Lean checks the split identity, the complete set of canonical roots and the
three ideal-product certificates. No root scan or class group output is assumed.
-/

noncomputable section
namespace MO239499.At337.ThreeRoots
open MO239499.At337.Cubic
open MO239499.At337.RootTest (Root)
open MO239499.At337.RootInterval

def rows : List Witness := [
  ⟨118399, 41277, 3, 13936728854924136720711, -15618358487893920013, -35040899140054338⟩,
  ⟨118399, 92262, 5, -53638932739923012489084411623615886553858, 60191485573713768479511687312787887199, 134953675690182573436831516902371255⟩,
  ⟨118399, 103259, 3, 1713545171058157822684718071477515061488897086539344943707210805226539764024586857, -1920304473551512599856410519951798229672832632499615881782016502148920422437288, -4308339793075793573571609944804756593601810662243848909134027917359609575047⟩]

theorem prime_here : Nat.Prime 118399 := by norm_num

/-- The three elementary symmetric functions give the coefficients modulo p. -/
theorem factorization (x : ZMod 118399) :
    cubic x = (x - 41277) * ((x - 92262) * (x - 103259)) :=
  ThreeLinear.factor (u := 41277) (v := 92262) (w := 103259)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x

theorem root_keys (r : ℕ) (hr : r < 118399) :
    Root 118399 r ↔ r = 41277 ∨ r = 92262 ∨ r = 103259 := by
  refine ThreeLinear.keys (a := 41277) (b := 92262) (c := 103259) prime_here
    (by decide) (by decide) (by decide) ?_ hr
  intro x
  simpa only [Nat.cast_ofNat] using factorization x

/-- Prove coverage directly by the split identity and three table lookups. -/
theorem all_roots : covered 118399 118399 rows = true :=
  ThreeLinear.singleton (ThreeLinear.cover_at (xs := rows) root_keys
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Check all membership and norm conditions on the three generators. -/
theorem all_certificates : certificates rows = true := by decide +kernel

theorem interval : Interval 118399 118399 :=
  of_checks (by decide) all_roots all_certificates

/-- Remove exactly this prime from the previously outstanding interval. -/
theorem remaining_iff : Interval 74 118452 ↔
    Interval 74 118398 ∧ Interval 118400 118452 := by
  constructor
  · intro h
    exact ⟨fun p hp hl hu => h p hp hl (by omega),
      fun p hp hl hu => h p hp (by omega) hu⟩
  · rintro ⟨lo, hi⟩ p hp hl hu
    by_cases h : p < 118399
    · exact lo p hp hl (by omega)
    by_cases h' : 118399 < p
    · exact hi p hp (by omega) hu
    exact interval p hp (by omega) (by omega)

end MO239499.At337.ThreeRoots

end
end

-- CubicPower337.lean
section

/-!
# MO 239499 · Certifying that the cubic at (1,337) has no root

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Use Cubic337.times_eval to check powers and a multiplicative inverse in
the quotient. The only field identity needed for exclusion is ZMod.pow_card.
-/

noncomputable section
namespace MO239499.At337.CubicPower
open Polynomial
open MO239499.At337.Cubic
open MO239499.At337.RootTest (Root root_iff)
open MO239499.At337.RootInterval

variable {p : ℕ} {R : Type} [CommRing R] {t : R}

def reduceVec (p : ℕ) (v : Vec) : Vec :=
  (v.1 % (p : ℤ), v.2.1 % (p : ℤ), v.2.2 % (p : ℤ))

def varVec : Vec := (0,1,0)

def lessX (v : Vec) : Vec := (v.1, v.2.1 - 1, v.2.2)

/-- Bits follow the implicit leading 1 and are supplied least significant first. -/
def power (p : ℕ) (bs : List Bool) : ℕ × Vec :=
  bs.foldr (fun b u =>
    let v := reduceVec p (times u.2 u.2)
    match b with
    | false => (u.1 + u.1, v)
    | true => (u.1 + u.1 + 1, reduceVec p (times v varVec))) (1, varVec)

theorem cast_mod (hz : (p : R) = 0) (n : ℤ) :
    ((n % (p : ℤ) : ℤ) : R) = (n : R) := by
  have h := congrArg (fun z : ℤ => (z : R)) (Int.emod_add_mul_ediv n (p : ℤ))
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hz, zero_mul, add_zero] using h

theorem ev_reduce (hz : (p : R) = 0) (v : Vec) :
    ev (reduceVec p v) t = ev v t := by
  simp only [reduceVec, ev, cast_mod hz]

theorem ev_var : ev varVec t = t := by simp [varVec, ev]

theorem ev_less (v : Vec) : ev (lessX v) t = ev v t - t := by
  simp only [ev, lessX, Int.cast_sub, Int.cast_one]
  ring

/-- Evaluate a power at any root, including the universal root in the quotient. -/
theorem power_eval (hz : (p : R) = 0) (ht : cubic t = 0) (bs : List Bool) :
    ev (power p bs).2 t = t ^ (power p bs).1 := by
  unfold power
  induction bs with
  | nil => simpa only [List.foldr_nil, pow_one] using (ev_var (t := t))
  | cons b bs ih =>
    cases b <;> simp only [List.foldr_cons, ev_reduce hz, times_eval ht, ev_var, ih, pow_succ, pow_add]

variable {bs : List Bool} {v u : Vec}

/-- A checked inverse for the reduced remainder lifts to the entire power. -/
theorem inverse_at (hz : (p : R) = 0) (ht : cubic t = 0)
    (he : power p bs = (p,v))
    (hi : reduceVec p (times u (lessX v)) = (1,0,0)) :
    ev u t * (t^p - t) = 1 := by
  have h := power_eval hz ht bs
  rw [he] at h
  change ev v t = t^p at h
  rw [← h, ← ev_less, ← times_eval ht, ← ev_reduce hz (times u (lessX v)), hi]
  simp [ev]

/-- Lift the inverse modulo the cubic to a polynomial Bézout identity. -/
theorem coprime (he : power p bs = (p,v))
    (hi : reduceVec p (times u (lessX v)) = (1,0,0)) :
    IsCoprime (poly (ZMod p)) (X^p - X) := by
  have hz : (p : AdjoinRoot (poly (ZMod p))) = 0 := by
    have h := congrArg (AdjoinRoot.of (poly (ZMod p))) (CharP.cast_eq_zero (ZMod p) p)
    rwa [map_natCast, map_zero] at h
  have hu := inverse_at hz (gen_eq (ZMod p)) he hi
  have hd : poly (ZMod p) ∣ 1 - ev u X * (X^p - X) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_one, map_mul, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero, eq_comm]
    simpa only [ev, map_add, map_mul, map_intCast, map_pow, AdjoinRoot.mk_X, gen] using hu
  obtain ⟨q,hq⟩ := hd
  exact ⟨q, ev u X, by rw [mul_comm q, ← hq, sub_add_cancel]⟩

/-- Every field element satisfies Fermat's identity, so none is a cubic root. -/
theorem no_root (hp : p.Prime) (h : IsCoprime (poly (ZMod p)) (X^p - X)) (r : ℕ) :
    ¬ Root p r := by
  let : Fact p.Prime := ⟨hp⟩
  intro hr
  obtain ⟨a,b,hab⟩ := h
  have hx := congrArg (aeval (r : ZMod p)) hab
  rw [map_add, map_mul, eval_cubic, (root_iff p r).mpr hr, mul_zero, zero_add,
    map_mul, map_sub, map_pow, aeval_X, ZMod.pow_card, sub_self, mul_zero, map_one] at hx
  exact zero_ne_one hx

/-- The empty table suffices for this prime. No iteration through residues. -/
theorem empty_coverage (hn : ∀ r, ¬ Root p r) : covered p p [] = true := by
  have he : List.range' p (p + 1 - p) = [p] := by
    rw [show p + 1 - p = 1 by omega]
    rfl
  rw [covered, he, List.all_cons, Bool.and_eq_true]
  refine ⟨?_, rfl⟩
  rw [coveredAt, Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro r _
  have h : isRoot p r = false := by
    simpa only [isRoot, beq_eq_false_iff_ne, Root] using hn r
  rw [h, Bool.not_false, Bool.true_or]

end MO239499.At337.CubicPower

end
end

-- NoRoot337.lean
section

/-!
# MO 239499 · No cubic root at 118411 for (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
The proof uses a binary power and a quadratic inverse, with no enumeration.
-/

noncomputable section
namespace MO239499.At337.NoRoot
open Polynomial
open MO239499.At337.Cubic
open MO239499.At337.CubicPower
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

def bits : List Bool :=
  [true,true,false,true,false,false,false,true,false,true,true,true,false,false,true,true]

theorem prime_here : Nat.Prime 118411 := by norm_num

/-- Coefficients in increasing degree. The exponent is part of the check. -/
theorem power_check :
    power 118411 bits = (118411, 10068, 41506, 107350) := by decide +kernel

/-- Multiply the remainder of X^118411 - X by its inverse modulo the cubic. -/
theorem inverse_check :
    reduceVec 118411 (times (30878,69888,11444) (lessX (10068,41506,107350))) =
      (1,0,0) := by decide +kernel

theorem coprime_here : IsCoprime (poly (ZMod 118411)) (X^118411 - X) :=
  CubicPower.coprime power_check inverse_check

theorem excluded (r : ℕ) : ¬ Root 118411 r :=
  no_root prime_here coprime_here r

theorem all_roots : covered 118411 118411 [] = true :=
  empty_coverage excluded

theorem interval : Interval 118411 118411 :=
  of_checks (by decide) all_roots (by decide +kernel)

/-- Remove exactly this prime from the upper interval left after 118399. -/
theorem remaining_iff : Interval 118400 118452 ↔
    Interval 118400 118410 ∧ Interval 118412 118452 := by
  constructor
  · intro h
    exact ⟨fun p hp hl hu => h p hp hl (by omega),
      fun p hp hl hu => h p hp (by omega) hu⟩
  · rintro ⟨lo, hi⟩ p hp hl hu
    by_cases h : p < 118411
    · exact lo p hp hl (by omega)
    by_cases h' : 118411 < p
    · exact hi p hp (by omega) hu
    exact interval p hp (by omega) (by omega)

end MO239499.At337.NoRoot

end
end

-- UpperKeys337.lean
section

/-!
# MO 239499 · Exact prime list and three singleton tests at (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
The original sieve retains three composites as well as the six primes.
Extra trial divisors are checked to lie strictly below the interval.
The singleton tests use Quadratic337 and the same canonical root predicate.
-/

namespace MO239499.At337.UpperKeys
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)
open MO239499.At337

def keep (p : ℕ) : Bool :=
  sieve p && [79,83,167].all (fun d => p % d != 0)

theorem retain {p : ℕ} (hp : p.Prime) (hl : 118399 ≤ p) : keep p = true := by
  rw [keep, prime_kept hp, Bool.true_and, List.all_eq_true]
  intro d hd
  have hb : 2 ≤ d ∧ d < 118399 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  have hn : p % d ≠ 0 := fun h =>
    (ne_of_lt (hb.2.trans_le hl)) ((Nat.dvd_prime_two_le hp hb.1).mp (Nat.dvd_of_mod_eq_zero h))
  simp [hn]

def primes : List ℕ := [118399,118409,118411,118423,118429,118453]

theorem survivors :
    (List.range' 118399 (118456 + 1 - 118399)).filter keep = primes := by
  decide +kernel

theorem prime409 : Nat.Prime 118409 := by norm_num

theorem prime423 : Nat.Prime 118423 := by norm_num

theorem prime429 : Nat.Prime 118429 := by norm_num

theorem prime_iff (p : ℕ) :
    (p.Prime ∧ 118399 ≤ p ∧ p ≤ 118456) ↔ p ∈ primes := by
  constructor
  · rintro ⟨hp, hl, hu⟩
    rw [← survivors, List.mem_filter, List.mem_range'_1]
    exact ⟨⟨hl, by omega⟩, retain hp hl⟩
  · intro h
    simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ThreeRoots.prime_here, by decide, by decide⟩
    · exact ⟨prime409, by decide, by decide⟩
    · exact ⟨NoRoot.prime_here, by decide, by decide⟩
    · exact ⟨prime423, by decide, by decide⟩
    · exact ⟨prime429, by decide, by decide⟩
    · exact ⟨Unique.prime_top, by decide, by decide⟩

/-- A canonical root and an Euler test for the remaining quadratic factor. -/
def singleCheck (p r d : ℕ) : Bool :=
  isRoot p r && decide (r < p ∧ (d + 3*r^2) % p = (4*596392) % p ∧
    d % p ≠ 0 % p ∧ d^(p/2) % p = p - 1 ∧ p - 1 ≠ 1 % p)

theorem single_iff {p r d : ℕ} (hp : p.Prime) (h : singleCheck p r d = true)
    (s : ℕ) : (s < p ∧ Root p s) ↔ s = r := by
  rw [singleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, hr, hd, hn, he, hne⟩ := h
  have hroot : Root p r := by simpa only [isRoot, beq_iff_eq, Root] using ht
  have hns := Quadratic.nonsquare hp d hd hn (fun hh => hne (he.symm.trans hh))
  constructor
  · exact fun hs => Quadratic.unique hp hr hroot hns hs.1 hs.2
  · rintro rfl
    exact ⟨hr, hroot⟩

theorem at409 (r : ℕ) : (r < 118409 ∧ Root 118409 r) ↔ r = 78955 :=
  single_iff (d := 95591) prime409 (by decide +kernel) r

theorem at423 (r : ℕ) : (r < 118423 ∧ Root 118423 r) ↔ r = 10046 :=
  single_iff (d := 58371) prime423 (by decide +kernel) r

theorem at429 (r : ℕ) : (r < 118429 ∧ Root 118429 r) ↔ r = 57731 :=
  single_iff (d := 17088) prime429 (by decide +kernel) r

end MO239499.At337.UpperKeys

end

-- Upper337.lean
section

/-!
# MO 239499 · All prime norms from 118399 through 118456 at (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Join the split, empty and singleton proofs. Match the seven exact keys to
the generators, then remove the whole upper interval from the class test.
-/

noncomputable section
namespace MO239499.At337.Upper
open scoped NumberField
open MO239499.At337
open MO239499.At337.UpperKeys
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)
open MO239499.At337.PrimeClass (dClass)
open MO239499.At337.SmallPrimes MO239499.At337.KernelBound

def keys : List (ℕ × ℕ) :=
  [(118399,41277), (118399,92262), (118399,103259), (118409,78955),
   (118423,10046), (118429,57731), (118453,77707)]

/-- No missing roots, and every listed pair really meets the hypotheses. -/
theorem key_iff (p r : ℕ) :
    (p.Prime ∧ 118399 ≤ p ∧ p ≤ 118456 ∧ r < p ∧ Root p r) ↔ (p,r) ∈ keys := by
  constructor
  · rintro ⟨hp, hl, hu, hr, ht⟩
    have hm := (UpperKeys.prime_iff p).mp ⟨hp, hl, hu⟩
    simp only [UpperKeys.primes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (ThreeRoots.root_keys r hr).mp ht with rfl | rfl | rfl <;> decide +kernel
    · rw [(at409 r).mp ⟨hr, ht⟩]
      decide +kernel
    · exact (NoRoot.excluded r ht).elim
    · rw [(at423 r).mp ⟨hr, ht⟩]
      decide +kernel
    · rw [(at429 r).mp ⟨hr, ht⟩]
      decide +kernel
    · rw [Unique.unique_root r hr ht]
      decide +kernel
  · intro hk
    have hall : keys.all (fun z => decide (z.1 ∈ UpperKeys.primes ∧ z.2 < z.1) &&
        isRoot z.1 z.2) = true := by decide +kernel
    have hw := List.all_eq_true.mp hall (p,r) hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, isRoot, beq_iff_eq] at hw
    obtain ⟨hp, hl, hu⟩ := (UpperKeys.prime_iff p).mpr hw.1.1
    exact ⟨hp, hl, hu, hw.1.2, hw.2⟩

/-- New generators in the gap. Auxiliary indices 4, 5, 0 mean T, T P₂, 1. -/
def extra : List Witness := [
  ⟨118409, 78955, 4, 489920351923433069782172438215034342533445898085386674, -2197608144625897951751036729397286357098783701683577, 2464421512227781448977952749146781260568497598183⟩,
  ⟨118423, 10046, 5, -13692973269398226684925984918955289755974, 15345190934890302413537592523402148099, 34428028288067387867330073400982547⟩,
  ⟨118429, 57731, 0, 48938593902632573250265682953613727735109, -203653115720222839742635504784276398308, 210596165967226080213672311054169732⟩]

def rows : List Witness := ThreeRoots.rows ++ extra ++ Unique.rows

theorem row_keys : rows.map (fun z => (z.p,z.r)) = keys := by decide +kernel

/-- Check both memberships and the norm equation for all seven generators. -/
theorem all_certificates : certificates rows = true := by decide +kernel

/-- Recover the required class condition from an exact key list and valid rows. -/
theorem of_keys {lo hi : ℕ} {xs : List Witness} {ks : List (ℕ × ℕ)}
    (h5 : 5 ≤ lo)
    (hk : ∀ p r : ℕ, (p.Prime ∧ lo ≤ p ∧ p ≤ hi ∧ r < p ∧ Root p r) ↔ (p,r) ∈ ks)
    (hm : xs.map (fun z => (z.p,z.r)) = ks) (hv : certificates xs = true) :
    Interval lo hi := by
  intro p hp hl hu r hr ht
  have h := (hk p r).mp ⟨hp,hl,hu,hr,ht⟩
  rw [← hm, List.mem_map] at h
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨hp',hr'⟩ := Prod.mk.inj he
  have hc := List.all_eq_true.mp hv z hz
  change RowCertificate.valid z.p z.r z.i z.a z.b z.c = true at hc
  rw [hp',hr'] at hc
  exact RowCertificate.certify hp (h5.trans hl) ht z.i z.a z.b z.c hc

theorem interval : Interval 118399 118456 :=
  of_keys (by decide) key_iff row_keys all_certificates

theorem trim : Interval 74 118456 ↔ Interval 74 118398 := by
  constructor
  · exact fun h p hp hl hu => h p hp hl (by omega)
  · intro h p hp hl hu
    by_cases hb : p ≤ 118398
    · exact h p hp hl hb
    exact interval p hp (by omega) hu

/-- Together with the prefix through 73, only the middle interval remains. -/
theorem cover_iff : Covers dClass ↔ Interval 74 118398 :=
  Through73.cover_iff.trans trim

theorem combined_bound (h : Interval 74 118398) :
    Nat.card Attained * Nat.card (SqKernel (ClassGroup (𝓞 Cubic.K))) ≤ 4 :=
  Through73.combined_bound (trim.mpr h)

end MO239499.At337.Upper

end
end

-- BatchRoots337.lean
section

/-!
# MO 239499 · Reusable root certificates for the (1,337) class cover

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
The entries carry arithmetic data, with one soundness proof for each kind.
Primality is checked by trial division after the original small sieve.
-/

noncomputable section
namespace MO239499.At337.Batch
open MO239499.At337
open MO239499.At337.Cubic (Vec cubic times)
open MO239499.At337.RootInterval
open MO239499.At337.RootTest (Root)

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range' 2 (Nat.sqrt p - 1)).all (fun d => decide (p % d ≠ 0))

theorem trial_iff (p : ℕ) : trial p = true ↔ p.Prime := by
  rw [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun d hd hu hdv => ?_⟩
    have hm : d ∈ List.range' 2 (Nat.sqrt p - 1) := by
      rw [List.mem_range'_1]
      omega
    exact (of_decide_eq_true (h d hm)) (Nat.mod_eq_zero_of_dvd hdv)
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun d hd => ?_⟩
    rw [List.mem_range'_1] at hd
    rw [decide_eq_true_eq]
    exact fun hz => h d hd.1 (by omega) (Nat.dvd_of_mod_eq_zero hz)

def primeList (lo hi : ℕ) : List ℕ :=
  ((List.range' lo (hi + 1 - lo)).filter sieve).filter trial

theorem primeList_iff (lo hi p : ℕ) :
    (p.Prime ∧ lo ≤ p ∧ p ≤ hi) ↔ p ∈ primeList lo hi := by
  rw [primeList, List.mem_filter, List.mem_filter, List.mem_range'_1, trial_iff]
  constructor
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨⟨hl, by omega⟩, prime_kept hp⟩, hp⟩
  · rintro ⟨⟨⟨hl,hu⟩,_⟩,hp⟩
    exact ⟨hp, hl, by omega⟩

inductive Cert where
  | single (r d : ℕ)
  | split (a b c : ℕ)
  | empty (bits : List Bool) (v u : Vec)

def roots : Cert → List ℕ
  | .single r _ => [r]
  | .split a b c => [a,b,c].dedup
  | .empty _ _ _ => []

def valid (p : ℕ) : Cert → Bool
  | .single r d => UpperKeys.singleCheck p r d
  | .split a b c => decide (a < p ∧ b < p ∧ c < p ∧
      (a+b+c) % p = 0 ∧ (a*b+a*c+b*c+596392) % p = 0 ∧ (a*b*c+177274290) % p = 0)
  | .empty bs v u => decide (CubicPower.power p bs = (p,v) ∧
      CubicPower.reduceVec p (times u (CubicPower.lessX v)) = (1,0,0))

private theorem mod_zero {n p : ℕ} (h : n % p = 0) : (n : ZMod p) = 0 :=
  (CharP.cast_eq_zero_iff (ZMod p) p n).mpr (Nat.dvd_of_mod_eq_zero h)

/-- The listed roots are exactly the canonical solutions. Repeated factors are allowed. -/
theorem valid_iff {p : ℕ} (hp : p.Prime) (c : Cert) (hc : valid p c = true) (r : ℕ) :
    (r < p ∧ Root p r) ↔ r ∈ roots c := by
  cases c with
  | single a d =>
    rw [roots, List.mem_singleton]
    exact UpperKeys.single_iff (r := a) (d := d) hp hc r
  | empty bs v u =>
    rw [valid, decide_eq_true_eq] at hc
    have hn := CubicPower.no_root hp (CubicPower.coprime hc.1 hc.2) r
    simp [roots, hn]
  | split a b c =>
    rw [valid, decide_eq_true_eq] at hc
    obtain ⟨ha,hb,hc,h₂,h₁,h₀⟩ := hc
    have hf (x : ZMod p) : cubic x = (x - a) * ((x - b) * (x - c)) := by
      apply ThreeLinear.factor
      · simpa only [Nat.cast_add] using mod_zero h₂
      · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using mod_zero h₁
      · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using mod_zero h₀
    simp only [roots, List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · exact fun h => (ThreeLinear.keys hp ha hb hc hf h.1).mp h.2
    · intro h
      have hr : r < p := by omega
      exact ⟨hr, (ThreeLinear.keys hp ha hb hc hf hr).mpr h⟩

end MO239499.At337.Batch

end
end

-- BatchInterval337.lean
section

/-!
# MO 239499 · From a generated block to the class bound for (1,337)

Alienchisel · 31 December 2026 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Compare the prime list to the entire interval and the witness keys to the
complete list of roots before applying Upper.of_keys.
-/

noncomputable section
namespace MO239499.At337.Batch
open MO239499.At337
open MO239499.At337.RootTest (Root)
open MO239499.At337.RootInterval

structure Block where
  lo : ℕ
  hi : ℕ
  entries : List (ℕ × Cert)
  rows : List Witness

def Block.keys (b : Block) : List (ℕ × ℕ) :=
  b.entries.flatMap fun z => (roots z.2).map fun r => (z.1,r)

/-- Everything checked on the generated input, with both endpoints included. -/
def Block.check (b : Block) : Bool :=
  decide (5 ≤ b.lo ∧ b.lo ≤ b.hi ∧
    b.entries.map Prod.fst = primeList b.lo b.hi ∧
    b.entries.all (fun z => valid z.1 z.2) = true ∧
    b.rows.map (fun z => (z.p,z.r)) = b.keys ∧
    certificates b.rows = true)

variable {b : Block}

theorem prime_iff (h : b.check = true) (p : ℕ) :
    (p.Prime ∧ b.lo ≤ p ∧ p ≤ b.hi) ↔ p ∈ b.entries.map Prod.fst := by
  rw [Block.check, decide_eq_true_eq] at h
  rw [h.2.2.1, primeList_iff]

theorem key_iff (h : b.check = true) (p r : ℕ) :
    (p.Prime ∧ b.lo ≤ p ∧ p ≤ b.hi ∧ r < p ∧ Root p r) ↔ (p,r) ∈ b.keys := by
  have hm := prime_iff h p
  rw [Block.check, decide_eq_true_eq] at h
  have hv := List.all_eq_true.mp h.2.2.2.1
  rw [Block.keys, List.mem_flatMap]
  constructor
  · rintro ⟨hp,hl,hu,hr,ht⟩
    obtain ⟨⟨q,c⟩,hc,he⟩ := List.mem_map.mp (hm.mp ⟨hp,hl,hu⟩)
    change q = p at he
    subst q
    refine ⟨(p,c),hc,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
    exact (valid_iff hp c (hv (p,c) hc) r).mp ⟨hr,ht⟩
  · rintro ⟨⟨q,c⟩,hc,he⟩
    obtain ⟨s,hs,heq⟩ := List.mem_map.mp he
    change (q,s) = (p,r) at heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨hp,hl,hu⟩ := hm.mpr (List.mem_map.mpr ⟨(_,c),hc,rfl⟩)
    exact ⟨hp,hl,hu,(valid_iff hp c (hv (_,c) hc) _).mpr hs⟩

theorem interval (h : b.check = true) : Interval b.lo b.hi := by
  have hk := key_iff h
  rw [Block.check, decide_eq_true_eq] at h
  exact Upper.of_keys h.1 hk h.2.2.2.2.1 h.2.2.2.2.2

/-- Remove this entire block from a test ending at the same upper endpoint. -/
theorem trim (h : b.check = true) (start : ℕ) :
    Interval start b.hi ↔ Interval start (b.lo - 1) := by
  have hc := interval h
  rw [Block.check, decide_eq_true_eq] at h
  have hlo := h.1
  have hle := h.2.1
  constructor
  · exact fun prev p hp hl hu => prev p hp hl (by omega)
  · intro prev p hp hl hu
    by_cases hb : p < b.lo
    · exact prev p hp hl (by omega)
    exact hc p hp (by omega) hu

end MO239499.At337.Batch

end
end
