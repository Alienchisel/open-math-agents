import MO239499Five
import MO239499Cubic337
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MO 239499 · From square classes to rational doubles

Alienchisel · On ordinarybob’s R3 refined by 1-13rm0d.
The class bound is supplied in MO239499Four. The tests below retain the
original curve model and rational point P.
-/

-- EqualClass337.lean
section

/-!
# MO 239499 · Equal root-ideal labels at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
The common-reference argument follows xdaybreakerx's
BSDRestrictedSquareClasses.finite_kernel_squareClassMap (Wiki 273702).
Import the general class_sq_one and field_product lemmas of EqualClass49.
The label construction is adapted from that file to the two parity tests
at 337. The last theorem supplies both signed norms from the curve equations.

Here d is a common integral reference, distinct in role from the class
dClass of the prime above 3. The reference need not have square norm.
-/

noncomputable section
namespace MO239499.At337.EqualClass
open scoped NumberField nonZeroDivisors
open MO239499.At337.Cubic (K)
open MO239499.At337.Integral (alpha norm_alpha)
open MO239499.At337.Local (f)
open MO239499.At337.PairSquare
open MO239499.At337.KernelBound (SqKernel)
open MO239499.At49.EqualClass (class_sq_one field_product)

variable {a b d : 𝓞 K}

/-- The canonical square root ideal relative to a reference of the same pattern. -/
def pairedRoot (ha : Allowed (Ideal.span {a})) (hd : Allowed (Ideal.span {d}))
    (h : pattern (Ideal.span {a}) = pattern (Ideal.span {d})) :
    (Ideal (𝓞 K))⁰ :=
  ⟨halfIdeal (Ideal.span {a} * Ideal.span {d}), mem_nonZeroDivisors_of_ne_zero (by
    intro hz
    apply mul_ne_zero ha.ne hd.ne
    rw [product_eq_square ha.ne hd.ne ((pattern_iff ha hd).mp h), hz, pow_two, zero_mul])⟩

theorem pairedRoot_sq (ha : Allowed (Ideal.span {a})) (hd : Allowed (Ideal.span {d}))
    (h : pattern (Ideal.span {a}) = pattern (Ideal.span {d})) :
    Ideal.span {a * d} = (pairedRoot ha hd h : Ideal (𝓞 K)) ^ 2 := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact product_eq_square ha.ne hd.ne ((pattern_iff ha hd).mp h)

/-- Retain the full class in the kernel of squaring, including nonidentity classes. -/
def label (ha : Allowed (Ideal.span {a})) (hd : Allowed (Ideal.span {d}))
    (h : pattern (Ideal.span {a}) = pattern (Ideal.span {d})) :
    SqKernel (ClassGroup (𝓞 K)) :=
  ⟨ClassGroup.mk0 (pairedRoot ha hd h),
    MonoidHom.mem_ker.mpr (class_sq_one _ (pairedRoot_sq ha hd h))⟩

/-- For our cubic, matching labels for a fixed reference give the field identity.
Neither the reference norm nor the class number occurs as a hypothesis. -/
theorem of_equal_labels (ha : Allowed (Ideal.span {a})) (hb : Allowed (Ideal.span {b}))
    (hd : Allowed (Ideal.span {d}))
    (ha' : pattern (Ideal.span {a}) = pattern (Ideal.span {d}))
    (hb' : pattern (Ideal.span {b}) = pattern (Ideal.span {d}))
    (he : label ha hd ha' = label hb hd hb')
    (na : IsSquare (Algebra.norm ℤ a)) (nb : IsSquare (Algebra.norm ℤ b)) :
    ∃ (u : (𝓞 K)ˣ) (w : K), Algebra.norm ℤ (u : 𝓞 K) = 1 ∧ w ≠ 0 ∧
      (a : K) * (b : K) = ((u : 𝓞 K) : K) * w ^ 2 := by
  have hn : IsSquare (Algebra.norm ℤ (a * b)) := by
    rw [map_mul]
    exact na.mul nb
  exact field_product (by simpa using ha.ne) (by simpa using hb.ne) (by simpa using hd.ne)
    (pairedRoot ha hd ha') (pairedRoot hb hd hb')
    (pairedRoot_sq ha hd ha') (pairedRoot_sq hb hd hb') (congrArg Subtype.val he) hn

/-- The label of an affine point relative to d. Only their parity patterns
must agree. The reference need not itself come from a point. -/
def pointLabel {x y : ℚ} (hx : y ^ 2 = f x) (hd : Allowed (Ideal.span {d}))
    (h : pattern (point x) = pattern (Ideal.span {d})) :
    SqKernel (ClassGroup (𝓞 K)) :=
  label (a := alpha x) (allowed_point hx) hd h

/-- For two affine rational points, matching labels relative to the same d
force the product of the numerators to be a norm-one unit times a nonzero
field square. The individual root ideals need not be principal. -/
theorem points_of_equal_labels {x y s t : ℚ} (hx : y ^ 2 = f x) (hs : t ^ 2 = f s)
    (hd : Allowed (Ideal.span {d}))
    (hxd : pattern (point x) = pattern (Ideal.span {d}))
    (hsd : pattern (point s) = pattern (Ideal.span {d}))
    (he : pointLabel hx hd hxd = pointLabel hs hd hsd) :
    ∃ (u : (𝓞 K)ˣ) (w : K), Algebra.norm ℤ (u : 𝓞 K) = 1 ∧ w ≠ 0 ∧
      (alpha x : K) * (alpha s : K) = ((u : 𝓞 K) : K) * w ^ 2 :=
  of_equal_labels (a := alpha x) (b := alpha s)
    (allowed_point hx) (allowed_point hs) hd hxd hsd he
    ((isSquare_iff_exists_sq _).mpr ⟨y.num, norm_alpha hx⟩)
    ((isSquare_iff_exists_sq _).mpr ⟨t.num, norm_alpha hs⟩)

end MO239499.At337.EqualClass

end
end

-- LabelFiber337.lean
section

/-!
# MO 239499 · Four field square classes per root-ideal label at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Generalize the translation and cover in Alienchisel's LabelFiber49.
Use UnitBound49.cubic_cover (following physbuzz, LTS PR 17300) unchanged.
EqualClass337 supplies the pair identity via the common-reference method of
xdaybreakerx (Wiki 273702). The final bounds apply to the cleared numerators
and to the actual affine point classes, even when the label is unoccupied.
-/

noncomputable section
open scoped NumberField

namespace MO239499.CubicFiber

variable {F : Type} [Field F] {C : Type*}

/-- Embed an integral unit into the multiplicative group of the field. -/
def liftUnit (u : (𝓞 F)ˣ) : Fˣ :=
  Units.map (algebraMap (𝓞 F) F).toMonoidHom u

/-- If a*b = ε*z² and ε = e*v² then a*(b*e) = (e*v*z)². -/
theorem translate {a b : Fˣ} {ε e v : (𝓞 F)ˣ} {z : F}
    (h : (a : F) * (b : F) = ((ε : 𝓞 F) : F) * z ^ 2)
    (hu : ε = e * v ^ 2) :
    IsSquare ((a : F) * ((b * liftUnit e : Fˣ) : F)) := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨((e : 𝓞 F) : F) * ((v : 𝓞 F) : F) * z, ?_⟩
  change (a : F) * ((b : F) * ((e : 𝓞 F) : F)) = _
  rw [← mul_assoc, h, hu, pow_two v, Units.val_mul, Units.val_mul]
  push_cast
  ring

/-- The pair condition on a family of nonzero field elements. -/
def Paired (D : Set Fˣ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∃ (ε : (𝓞 F)ˣ) (z : F), Algebra.norm ℤ (ε : 𝓞 F) = 1 ∧
    (a : F) * (b : F) = ((ε : 𝓞 F) : F) * z ^ 2

/-- A cubic field and a map identifying elements whose product is a square.
Only a nonempty family needs a choice of base element. -/
theorem pair_cover [NumberField F] (hd : Module.finrank ℚ F = 3) (c : Fˣ → C)
    (hc : ∀ a b : Fˣ, IsSquare ((a : F) * (b : F)) → c a = c b)
    (D : Set Fˣ) (hp : Paired D) :
    ∃ S : Finset C, S.card ≤ 4 ∧ ∀ a ∈ D, c a ∈ S := by
  classical
  by_cases hn : D.Nonempty
  · obtain ⟨b, hb⟩ := hn
    obtain ⟨T, ht, _, cover⟩ := MO239499.At49.UnitBound.cubic_cover F hd
    refine ⟨T.image (fun e => c (b * liftUnit e)), Finset.card_image_le.trans ht, ?_⟩
    intro a ha
    obtain ⟨ε, z, hu, h⟩ := hp a ha b hb
    obtain ⟨e, he, v, hv⟩ := cover ε hu
    exact Finset.mem_image.mpr ⟨e, he, (hc a (b * liftUnit e) (translate h hv)).symm⟩
  · exact ⟨∅, by simp, fun a ha => (hn ⟨a, ha⟩).elim⟩

end MO239499.CubicFiber

namespace MO239499.At337.LabelFiber
open MO239499.CubicFiber
open MO239499.At337.Cubic (K finrank_three)
open MO239499.At337.Local (f)
open MO239499.At337.Integral (alpha alphaClass coe_alpha_ne_zero norm_alpha integral_reduction)
open MO239499.At337.Norm MO239499.At337.PairSquare
open MO239499.At337.EqualClass MO239499.At337.KernelBound

/-- A finite cover controls both finiteness and the cardinal. -/
theorem count_of_cover (D : Set Classes) {n : ℕ} (S : Finset Classes)
    (hs : S.card ≤ n) (h : ∀ c ∈ D, c ∈ S) :
    Finite ↥D ∧ Nat.card ↥D ≤ n := by
  let j : ↥D → ↥S := fun c => ⟨c.val, h c.val c.property⟩
  have hj : Function.Injective j := by
    intro a b he
    exact Subtype.ext (congrArg (fun t : ↥S => t.val) he)
  have hc := Nat.card_le_card_of_injective j hj
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hc
  exact ⟨Finite.of_injective j hj, hc.trans hs⟩

/-- A label can be any ideal class in the kernel of squaring. -/
abbrev Label := SqKernel (ClassGroup (𝓞 K))

variable {d : 𝓞 K}

/-- All nonzero field elements represented by allowed algebraic integers of
square signed norm with a given pattern and root label relative to d.
Only the pattern of the reference is used to restrict parity. -/
def fiber (hd : Allowed (Ideal.span {d})) (l : Label) : Set Kˣ :=
  {x | ∃ (a : 𝓞 K) (ha : Allowed (Ideal.span {a}))
      (h : pattern (Ideal.span {a}) = pattern (Ideal.span {d})),
    IsSquare (Algebra.norm ℤ a) ∧ label ha hd h = l ∧ (x : K) = (a : K)}

/-- Field square classes represented in the fiber. -/
def classes (hd : Allowed (Ideal.span {d})) (l : Label) : Set Classes :=
  classOf '' fiber hd l

/-- Place a representative in its own label. An equal class can use a
different field representative, for instance after clearing denominators. -/
theorem mem_classes {a : 𝓞 K} (ha : Allowed (Ideal.span {a}))
    (hd : Allowed (Ideal.span {d}))
    (h : pattern (Ideal.span {a}) = pattern (Ideal.span {d}))
    (hn : IsSquare (Algebra.norm ℤ a)) (x : Kˣ) (hx : (x : K) = (a : K)) :
    classOf x ∈ classes hd (label ha hd h) :=
  ⟨x, ⟨a, ha, h, hn, rfl, hx⟩, rfl⟩

/-- Two elements in this fiber have a product equal to a norm-one unit
times a field square. The common class can be nonprincipal. -/
theorem fiber_paired (hd : Allowed (Ideal.span {d})) (l : Label) :
    Paired (fiber hd l) := by
  rintro x ⟨a, ha, had, na, hla, hx⟩ y ⟨b, hb, hbd, nb, hlb, hy⟩
  obtain ⟨u, w, hu, _, hw⟩ :=
    of_equal_labels ha hb hd had hbd (hla.trans hlb.symm) na nb
  exact ⟨u, w, hu, by rw [hx, hy, hw]⟩

/-- A finite cover even if no element has this label. -/
theorem class_cover (hd : Allowed (Ideal.span {d})) (l : Label) :
    ∃ S : Finset Classes, S.card ≤ 4 ∧ ∀ c ∈ classes hd l, c ∈ S := by
  obtain ⟨S, hs, hc⟩ := pair_cover finrank_three classOf
    (fun a b => (class_eq_iff_field a b).mpr) _ (fiber_paired hd l)
  refine ⟨S, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- Any subfamily of these classes inherits the cover and an actual finite count. -/
theorem count_subset (hd : Allowed (Ideal.span {d})) (l : Label) {D : Set Classes}
    (hD : D ⊆ classes hd l) : Finite ↥D ∧ Nat.card ↥D ≤ 4 := by
  obtain ⟨S, hs, hc⟩ := class_cover hd l
  exact count_of_cover D S hs (fun c h => hc c (hD h))

/-- The fixed-label bound includes every allowed representative of square signed norm. -/
theorem at_most_four (hd : Allowed (Ideal.span {d})) (l : Label) :
    Finite ↥(classes hd l) ∧ Nat.card ↥(classes hd l) ≤ 4 :=
  count_subset hd l (Set.Subset.refl _)

/-- Rational affine inputs with this pattern, reference and full root-ideal label. -/
def inputs (hd : Allowed (Ideal.span {d})) (l : Label) : Set ℚ :=
  {x | ∃ (y : ℚ) (hx : y ^ 2 = f x) (h : pattern (point x) = pattern (Ideal.span {d})),
    pointLabel hx hd h = l}

/-- Every numerator in the selected family belongs to the same label fiber. -/
theorem numerator_subset (hd : Allowed (Ideal.span {d})) (l : Label) :
    alphaClass '' inputs hd l ⊆ classes hd l := by
  rintro _ ⟨x, ⟨y, hx, h, hl⟩, rfl⟩
  rw [← hl]
  exact mem_classes (a := alpha x) (allowed_point hx) hd h
    ((isSquare_iff_exists_sq _).mpr ⟨y.num, norm_alpha hx⟩)
    (Units.mk0 (alpha x : K) (coe_alpha_ne_zero x)) rfl

/-- Clearing the denominator preserves the whole image at this fixed label. -/
theorem same_image (hd : Allowed (Ideal.span {d})) (l : Label) :
    alphaClass '' inputs hd l = pointClass '' inputs hd l := by
  apply Set.image_congr
  rintro x ⟨y, hx, _, _⟩
  obtain ⟨_, hi⟩ := integral_reduction hx
  exact hi.classEq

theorem numerators_at_most_four (hd : Allowed (Ideal.span {d})) (l : Label) :
    Finite ↥(alphaClass '' inputs hd l) ∧ Nat.card ↥(alphaClass '' inputs hd l) ≤ 4 :=
  count_subset hd l (numerator_subset hd l)

/-- Count field square classes of the points, with no nonemptiness assumption. -/
theorem points_at_most_four (hd : Allowed (Ideal.span {d})) (l : Label) :
    Finite ↥(pointClass '' inputs hd l) ∧ Nat.card ↥(pointClass '' inputs hd l) ≤ 4 := by
  rw [← same_image hd l]
  exact numerators_at_most_four hd l

end MO239499.At337.LabelFiber

end
end

-- AttainedClasses337.lean
section

/-!
# MO 239499 · Field square classes with attained parity at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt the union in Alienchisel's Sixteen49. We restrict to patterns that
occur on the curve. A rational witness supplies a reference for that
pattern, but the representatives in the set need not come from points.
Keep membership independent of the prime-interval certificates.
-/

noncomputable section
namespace MO239499.At337.Sixteen

open scoped NumberField
open MO239499.At337.Cubic (K)
open MO239499.At337.Local (f)
open MO239499.At337.Integral (alpha coe_alpha_ne_zero integral_reduction)
open MO239499.At337.Norm MO239499.At337.PairSquare
open MO239499.At337.KernelBound (Attained)

/-- The two bits must occur together at a rational affine point. -/
def Occurs (p : Pattern) : Prop :=
  ∃ x y : ℚ, y ^ 2 = f x ∧ pattern (point x) = p

/-- A class is in the family when it has one suitable integral representative.
The field unit x only records that this representative is nonzero. -/
def admissible : Set Classes :=
  {c | ∃ (a : 𝓞 K) (x : Kˣ), Allowed (Ideal.span {a}) ∧
    Occurs (pattern (Ideal.span {a})) ∧ IsSquare (Algebra.norm ℤ a) ∧
    (x : K) = (a : K) ∧ classOf x = c}

theorem mem_admissible {a : 𝓞 K} (ha : Allowed (Ideal.span {a}))
    (hp : Occurs (pattern (Ideal.span {a}))) (hn : IsSquare (Algebra.norm ℤ a))
    (x : Kˣ) (hx : (x : K) = (a : K)) : classOf x ∈ admissible :=
  ⟨a, x, ha, hp, hn, hx, rfl⟩

/-- A point of the required pattern provides an allowed reference. -/
abbrev Reference (p : Attained) :=
  {d : 𝓞 K // Allowed (Ideal.span {d}) ∧ pattern (Ideal.span {d}) = p.val}

theorem reference_exists (p : Attained) : Nonempty (Reference p) := by
  obtain ⟨x, y, h, hp⟩ := p.property
  exact ⟨⟨alpha x, allowed_point h, hp⟩⟩

def chooseRef (p : Attained) : Reference p := Classical.choice (reference_exists p)

/-- Use one reference per pattern, shared by all root-ideal labels. -/
abbrev Index := Attained × LabelFiber.Label

def layer (D : ∀ p : Attained, Reference p) (i : Index) : Set Classes :=
  LabelFiber.classes (D i.1).property.1 i.2

/-- Every system of references gives exactly the same union. -/
theorem mem_iff (D : ∀ p : Attained, Reference p) (c : Classes) :
    c ∈ admissible ↔ ∃ i : Index, c ∈ layer D i := by
  constructor
  · rintro ⟨a, x, ha, ho, hn, hx, rfl⟩
    let p : Attained := ⟨pattern (Ideal.span {a}), ho⟩
    have hp : pattern (Ideal.span {a}) = pattern (Ideal.span {(D p).val}) :=
      (D p).property.2.symm
    let l := EqualClass.label ha (D p).property.1 hp
    exact ⟨(p, l), LabelFiber.mem_classes ha (D p).property.1 hp hn x hx⟩
  · rintro ⟨i, hi⟩
    change c ∈ LabelFiber.classes (D i.1).property.1 i.2 at hi
    obtain ⟨x, ⟨a, ha, h, hn, _, hx⟩, rfl⟩ := hi
    refine mem_admissible ha ?_ hn x hx
    rw [h, (D i.1).property.2]
    exact i.1.property

/-- Empty layers and overlaps are harmless in the finite union bound. -/
theorem finite_cover :
    ∃ T : Finset Classes, T.card ≤ Nat.card Index * 4 ∧ ∀ c ∈ admissible, c ∈ T := by
  classical
  let := Fintype.ofFinite Index
  have each (i : Index) :
      ∃ S : Finset Classes, S.card ≤ 4 ∧ ∀ c ∈ layer chooseRef i, c ∈ S :=
    LabelFiber.class_cover (chooseRef i.1).property.1 i.2
  choose S hs hcover using each
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · calc
      _ ≤ ∑ i : Index, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Index, 4 := Finset.sum_le_sum fun i _ => hs i
      _ = Nat.card Index * 4 := by simp [Nat.card_eq_fintype_card]
  · intro c hc
    obtain ⟨i, hi⟩ := (mem_iff chooseRef c).mp hc
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hcover i c hi⟩

/-- Bound any subfamily without assuming its finiteness in advance. -/
theorem index_bound {D : Set Classes} (hD : D ⊆ admissible) :
    Finite ↥D ∧ Nat.card ↥D ≤ Nat.card Index * 4 := by
  obtain ⟨T, ht, h⟩ := finite_cover
  exact LabelFiber.count_of_cover D T ht (fun c hc => h c (hD hc))

/-- Clearing denominators gives a representative, and its class is unchanged. -/
theorem point_mem_admissible {x y : ℚ} (h : y ^ 2 = f x) :
    pointClass x ∈ admissible := by
  obtain ⟨_, hi⟩ := integral_reduction h
  rw [← hi.classEq]
  exact mem_admissible (a := alpha x) (allowed_point h) ⟨x, y, h, rfl⟩
    ((isSquare_iff_exists_sq _).mpr ⟨y.num, hi.signedNorm⟩)
    (Units.mk0 (alpha x : K) (coe_alpha_ne_zero x)) rfl

/-- All rational affine point classes, including points with denominators. -/
def affineClasses : Set Classes := pointClass '' {x : ℚ | ∃ y : ℚ, y ^ 2 = f x}

theorem affine_subset : affineClasses ⊆ admissible := by
  rintro _ ⟨x, ⟨y, h⟩, rfl⟩
  exact point_mem_admissible h

end MO239499.At337.Sixteen

end
end

-- Twist337.lean
section

/-!
# MO 239499 · The twist generates the square of the prime (13, w − 3)

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Use the full integral basis of Basis337, the evaluation map of Places337,
the cubic norm calculation and the linear ideal of Split337. The image
w ↦ 94 lifts the root 3 from modulus 13 to 169. Both ideals are the
kernel of this map, by containment and equality of indices.
-/

noncomputable section
namespace MO239499.At337.Twist

open scoped NumberField
open MO239499.At337.Local MO239499.At337.Cubic
open MO239499.At337.Split (linear linear_data)

local notation "O" => 𝓞 K

/-- Signed norm of an integral vector in the trial basis. -/
theorem value_norm (v : Vec) :
    Algebra.norm ℤ (value t m v) =
      normForm (toPowers v).1 (toPowers v).2.1 (toPowers v).2.2 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, value_eq]
  change Algebra.norm ℚ (algebraMap O K (ev (toPowers v) w)) = _
  rw [map_ev]
  exact field_norm _ _ _

theorem twist_norm : Algebra.norm ℤ (value t m twist) = 169 := by
  rw [value_norm]
  decide +kernel

/-- The certified root and its lift determine the two residue maps. -/
theorem prime_norm : Ideal.absNorm (linear 13 3) = 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (linear_data (p := 13) (r := 3) (by decide +kernel)).2

theorem root169 : cubic (94 : ZMod 169) = 0 := by decide +kernel

def ρ : O →+* ZMod 169 := residue 94 root169

theorem rho_w : ρ w = 94 := residue_w _ _

theorem rho_coords : ρ t = 47 ∧ ρ m = 18 := by
  simp only [t, m, genT, genM, map_sub, map_mul, map_pow, map_ofNat, rho_w]
  decide +kernel

theorem rho_twist : ρ (value t m twist) = 0 := by
  rw [map_value, rho_coords.1, rho_coords.2]
  decide +kernel

/-- Every residue is the image of a constant. -/
theorem rho_surjective : Function.Surjective ρ := by
  intro a
  exact ⟨(a.val : O), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem kernel_norm : Ideal.absNorm (RingHom.ker ρ) = 169 := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective rho_surjective).toEquiv,
    Nat.card_zmod]

/-- The generators map to 13 and 91, so all products of two map to zero. -/
theorem square_le_kernel : linear 13 3 ^ 2 ≤ RingHom.ker ρ := by
  rw [pow_two, linear, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change ρ (a * b) = 0
  rw [map_mul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [map_sub, map_natCast, rho_w] <;> decide +kernel

/-- An ideal inside the kernel with the same index equals the kernel. -/
theorem eq_kernel {I : Ideal O} (hle : I ≤ RingHom.ker ρ)
    (hn : Ideal.absNorm I = 169) : I = RingHom.ker ρ := by
  obtain ⟨J, he⟩ := Ideal.dvd_iff_le.mpr hle
  rw [he, map_mul, kernel_norm] at hn
  have hj : Ideal.absNorm J = 1 := by omega
  have hJ : J = 1 := (Ideal.absNorm_eq_one_iff.mp hj).trans Ideal.one_eq_top.symm
  rw [he, hJ, mul_one]

theorem square_eq_kernel : linear 13 3 ^ 2 = RingHom.ker ρ := by
  apply eq_kernel square_le_kernel
  rw [map_pow, prime_norm]
  decide

theorem twist_eq_kernel : Ideal.span {value t m twist} = RingHom.ker ρ := by
  apply eq_kernel
  · rw [Ideal.span_le]
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr rho_twist)
  · rw [Ideal.absNorm_span_singleton, twist_norm]
    decide

/-- In the full ring of integers the twist ideal is an ideal square. -/
theorem twist_ideal : Ideal.span {value t m twist} = linear 13 3 ^ 2 :=
  twist_eq_kernel.trans square_eq_kernel.symm

end MO239499.At337.Twist

end
end

-- Trial337.lean
section

/-!
# MO 239499 · The sixteen trial products at (1,337) are admissible

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Adapt CandidateMembers49 to the attained patterns. Two factors have
signed norm one. The twist has norm 169 and generates a square ideal.
Consequently the fourth flag alone selects the parity pattern.
-/

noncomputable section
namespace MO239499.At337.Trial

open scoped NumberField
open MO239499.At337.Cubic MO239499.At337.Local
open MO239499.At337.PairSquare MO239499.At337.Norm
open MO239499.At337.Integral (alpha norm_alpha)
open MO239499.At337.Sixteen (Occurs admissible mem_admissible)

local notation "O" => 𝓞 K

theorem unitA_norm : Algebra.norm ℤ (value t m unitA) = 1 := by
  rw [Twist.value_norm]
  decide +kernel

theorem unitB_norm : Algebra.norm ℤ (value t m unitB) = 1 := by
  rw [Twist.value_norm]
  decide +kernel

/-- The fourth factor is exactly the cleared numerator, including the denominator. -/
theorem known_eq : value t m known = alpha (9365220901 / 1674^2) := by
  have hn : (9365220901 / 1674^2 : ℚ).num = 9365220901 := by decide +kernel
  have hd : (9365220901 / 1674^2 : ℚ).den = 1674^2 := by decide +kernel
  rw [known_value, alpha, hn, hd, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]

/-- The signed norm and the two parity bits must belong to the same representative. -/
def Good (a : O) (l : Bool) : Prop :=
  Allowed (Ideal.span {a}) ∧ pattern (Ideal.span {a}) = (false, l) ∧
    IsSquare (Algebra.norm ℤ a)

theorem known_good : Good (value t m known) true := by
  rw [known_eq]
  exact ⟨allowed_point known_point, known_pattern,
    (isSquare_iff_exists_sq _).mpr ⟨_, norm_alpha known_point⟩⟩

/-- A nonzero square ideal has even exponent at every prime, including zero. -/
theorem good_of_square {a : O} {J : Ideal O} (hs : Ideal.span {a} = J ^ 2)
    (hn : Algebra.norm ℤ a ≠ 0) (h : IsSquare (Algebra.norm ℤ a)) : Good a false := by
  have hi : Ideal.span {a} ≠ 0 := by
    simpa using (Algebra.norm_ne_zero_iff.mp hn)
  have hj : J ≠ 0 := by
    intro he
    exact hi (by rw [hs, he, pow_two, zero_mul])
  have ev (P : Ideal O) (hp : P.IsPrime) : Even (multiplicity P (Ideal.span {a})) := by
    rw [hs, pow_two]
    exact (even_mul hj hj hp).mpr Iff.rfl
  obtain ⟨h3, h3'⟩ := pair_primes Split.data_three
  obtain ⟨h337, h337'⟩ := pair_primes Split.data_337
  refine ⟨⟨hi, fun P hp _ => ev P hp, iff_of_true (ev _ h3) (ev _ h3'),
    iff_of_true (ev _ h337) (ev _ h337')⟩, ?_, h⟩
  simp [pattern, bit, ev _ h3, ev _ h337]

theorem good_of_norm_one {a : O} (hn : Algebra.norm ℤ a = 1) : Good a false := by
  have hi : Ideal.absNorm (Ideal.span {a}) = 1 := by
    rw [Ideal.absNorm_span_singleton, hn, Int.natAbs_one]
  apply good_of_square (J := 1)
  · rw [one_pow, Ideal.absNorm_eq_one_iff.mp hi, Ideal.one_eq_top]
  · rw [hn]
    exact one_ne_zero
  · rw [hn]
    exact ⟨1, (one_mul _).symm⟩

theorem twist_good : Good (value t m twist) false := by
  apply good_of_square Twist.twist_ideal
  · rw [Twist.twist_norm]
    decide
  · rw [Twist.twist_norm]
    exact ⟨13, by decide⟩

/-- A factor with pattern (false,false) preserves both bits of the other factor. -/
theorem good_mul {a b : O} {l : Bool} (ha : Good a false) (hb : Good b l) :
    Good (a * b) l := by
  obtain ⟨ia, pa, na⟩ := ha
  obtain ⟨ib, pb, nb⟩ := hb
  have e3 : Even (multiplicity (Split.linear 3 0) (Ideal.span {a})) := by
    simpa [pattern, bit] using congrArg Prod.fst pa
  have e337 : Even (multiplicity (Split.linear 337 81) (Ideal.span {a})) := by
    simpa [pattern, bit] using congrArg Prod.snd pa
  unfold Good
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul]
  refine ⟨ia.mul ib, Eq.trans (pattern_eq.mpr ?_) pb, na.mul nb⟩
  rw [even_mul ia.ne ib.ne (pair_primes Split.data_three).1,
    even_mul ia.ne ib.ne (pair_primes Split.data_337).1]
  simp [e3, e337]

/-- The flag can replace a factor by one. -/
theorem good_use {v : Vec} {l : Bool} (hv : Good (value t m v) l) (i : Bool) :
    Good (value t m (useV i v)) (i && l) := by
  cases i
  · have h1 : value t m (1,0,0) = 1 := by simp [value]
    change Good (value t m (1,0,0)) false
    rw [h1]
    exact good_of_norm_one (map_one _)
  · exact hv

/-- Uniformly for all sixteen products, the last flag determines the pattern. -/
theorem good_weight (i j k l : Bool) : Good (value t m (weight i j k l)) l := by
  have ha := good_use (good_of_norm_one unitA_norm) i
  have hb := good_use (good_of_norm_one unitB_norm) j
  have hc := good_use twist_good k
  have hd := good_use known_good l
  simp only [Bool.and_false] at ha hb hc
  simp only [Bool.and_true] at hd
  rw [weight, value_mul table, value_mul table, value_mul table]
  exact good_mul ha (good_mul hb (good_mul hc hd))

/-- The two patterns have independent rational witnesses. -/
theorem occurs (l : Bool) : Occurs (false, l) := by
  cases l
  · exact MixedClass.two_witnesses.1
  · exact MixedClass.two_witnesses.2

theorem weight_ne (i j k l : Bool) : (value t m (weight i j k l) : O) ≠ 0 := by
  simpa using (good_weight i j k l).1.ne

theorem coe_weight_ne (i j k l : Bool) : ((value t m (weight i j k l) : O) : K) ≠ 0 :=
  (map_ne_zero_iff (algebraMap O K) (IsFractionRing.injective O K)).mpr (weight_ne i j k l)

/-- The field square class represented by the original trial vector. -/
def candidate (i j k l : Bool) : Classes :=
  classOf (Units.mk0 ((value t m (weight i j k l) : O) : K) (coe_weight_ne i j k l))

theorem candidate_mem (i j k l : Bool) : candidate i j k l ∈ admissible := by
  obtain ⟨ha, hp, hn⟩ := good_weight i j k l
  exact mem_admissible ha (hp.symm ▸ occurs l) hn
    (Units.mk0 ((value t m (weight i j k l) : O) : K) (coe_weight_ne i j k l)) rfl

end MO239499.At337.Trial

end
end

-- Distinct337.lean
section

/-!
# MO 239499 · The sixteen trial classes at (1,337) are distinct

Alienchisel · 1 January 2027 UTC. On ordinarybob's R3 refined by 1-13rm0d.
Compare Distinct731 and Norm49. Reuse the general integral-square
reduction in FieldTest49. Here we test products of two actual trial
vectors at four roots of the defining cubic.
-/

noncomputable section
namespace MO239499.At337.Distinct
open scoped NumberField
open MO239499.At337.Cubic MO239499.At337.Local MO239499.At337.Norm

local notation "O" => 𝓞 K

abbrev Bits := Bool × Bool × Bool × Bool

/-- The order of the switches is unit A, unit B, twist, known point. -/
def vector (a : Bits) : Vec := weight a.1 a.2.1 a.2.2.1 a.2.2.2

def candidate (a : Bits) : Classes := Trial.candidate a.1 a.2.1 a.2.2.1 a.2.2.2

/-- Evaluate the original integral vector when w is sent to r. -/
def atRoot {R : Type} [CommRing R] (r : R) (a : Bits) : R :=
  value (genT r) (genM r) (vector a)

theorem map_vector {R : Type} [CommRing R] {r : R} (hr : cubic r = 0) (a : Bits) :
    residue r hr (value t m (vector a)) = atRoot r a := by
  rw [map_value]
  simp only [atRoot, t, m, genT, genM, map_sub, map_mul, map_pow, map_ofNat, residue_w]

/-- If the classes coincide, the product is a square in K. Its root is
integral, so every reduction of the two representatives passes this test. -/
theorem product_at_root {a b : Bits} (h : candidate a = candidate b)
    {F : Type} [Field F] (r : F) (hr : cubic r = 0) :
    ∃ z : F, atRoot r a * atRoot r b = z * z := by
  have hs : IsSquare (((value t m (vector a) * value t m (vector b) : O) : K)) := by
    exact (class_eq_iff_field
      (Units.mk0 _ (Trial.coe_weight_ne a.1 a.2.1 a.2.2.1 a.2.2.2))
      (Units.mk0 _ (Trial.coe_weight_ne b.1 b.2.1 b.2.2.1 b.2.2.2))).mp h
  have he := MO239499.At49.FieldTest.reduce_square (residue r hr) _ hs
  rw [map_mul, map_vector, map_vector] at he
  exact he

theorem roots :
    cubic (1 : ZMod 3) = 0 ∧ cubic (0 : ZMod 5) = 0 ∧
    cubic (2 : ZMod 7) = 0 ∧ cubic (11 : ZMod 17) = 0 := by
  decide +kernel

/-- The four tests together separate all unordered pairs of different flags. -/
theorem separate : ∀ a b : Bits,
    (∃ z : ZMod 3, atRoot 1 a * atRoot 1 b = z*z) →
    (∃ z : ZMod 5, atRoot 0 a * atRoot 0 b = z*z) →
    (∃ z : ZMod 7, atRoot 2 a * atRoot 2 b = z*z) →
    (∃ z : ZMod 17, atRoot 11 a * atRoot 11 b = z*z) →
    a = b := by
  simp only [Prod.forall]
  decide +kernel

/-- Equality of the field square classes recovers all four flags. -/
theorem candidate_injective : Function.Injective candidate := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro a b h
  obtain ⟨h3, h5, h7, h17⟩ := roots
  exact separate a b (product_at_root h _ h3) (product_at_root h _ h5)
    (product_at_root h _ h7) (product_at_root h _ h17)

/-- The image of the trial list has exactly sixteen field square classes. -/
theorem card_candidates : Nat.card (Set.range candidate) = 16 := by
  rw [Nat.card_range_of_injective candidate_injective, Nat.card_eq_fintype_card]
  simp [Bits]

end MO239499.At337.Distinct

end
end

-- Halve337.lean
section

/-!
# MO 239499 · A trivial square class gives a rational double at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob’s R3 refined by 1-13rm0d.
Adapt Halve49 and Halve731 following Michael Stoll’s x − θ descent.
Use the cubic field and θ from Norm337. The basis is over ℚ and
does not require an integral basis calculation. The conclusion uses
the original Nodal.model 337, independently of the affine image bound.
-/

noncomputable section
namespace MO239499.At337.Halve
open scoped NumberField
open MO239499.At337.Cubic
open MO239499.At337.Local (f)

local notation "L" => Cubic.K
local notation "T" => (theta337 : L)

def omega : L := T ^ 2 + 3379 * T

def value (a b c : ℚ) : L := (a : L) + (b : L) * T + (c : L) * omega

private theorem eval_basis (v : Fin 3 → ℚ) :
    (powerBasis3 ℚ).equivFun.symm v =
      (v 0 : L) + (v 1 : L) * gen ℚ + (v 2 : L) * gen ℚ ^ 2 := by
  simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ, powerBasis3_apply,
    Algebra.smul_def, add_assoc]

theorem root_in_field : f T = 0 := by
  have h := congrArg (algebraMap (𝓞 L) L) theta337_root
  unfold f at h ⊢
  simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] using h

theorem omega_coordinates :
    omega = -1206606258 + 1352718 * gen ℚ + 3033 * gen ℚ ^ 2 := by
  have ht := gen_eq ℚ
  unfold cubic at ht
  unfold omega
  rw [Norm.theta_coe]
  linear_combination (gen ℚ + 896) * ht

/-- The last two coordinates of θ and ω have determinant 6066. -/
theorem value_coordinates (a b c : ℚ) :
    value a b c = (powerBasis3 ℚ).equivFun.symm
      ![a - 398721*b - 1206606258*c, 448*b + 1352718*c, b + 3033*c] := by
  rw [eval_basis, value, omega_coordinates, Norm.theta_coe]
  simp
  ring

/-- The inverse matrix works over ℚ for every field element. -/
theorem expand (z : L) : ∃ a b c : ℚ, value a b c = z := by
  let v := (powerBasis3 ℚ).equivFun z
  let c := (448 * v 2 - v 1) / 6066
  let b := v 2 - 3033 * c
  let a := v 0 + 398721 * b + 1206606258 * c
  refine ⟨a, b, c, ?_⟩
  rw [value_coordinates]
  have he : ![a - 398721*b - 1206606258*c, 448*b + 1352718*c, b + 3033*c] = v := by
    funext i
    fin_cases i <;> simp [a, b, c] <;> ring
  rw [he]
  exact (powerBasis3 ℚ).equivFun.symm_apply_apply z

theorem value_inj {a b c r s t : ℚ} (he : value a b c = value r s t) :
    a = r ∧ b = s ∧ c = t := by
  rw [value_coordinates, value_coordinates] at he
  have hv := (powerBasis3 ℚ).equivFun.symm.injective he
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  have h₂ := congrFun hv 2
  simp at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith⟩

theorem value_sq (a b c : ℚ) :
    value a b c ^ 2 = value
      (a^2 + 27597267*(2*b*c + 3379*c^2))
      (2*a*b - 3379*b^2 - 2*1052451*b*c + 27597267*c^2)
      (2*a*c + b^2 - 1052451*c^2) := by
  have ht : f T = 0 := root_in_field
  unfold f at ht
  unfold value omega
  push_cast
  linear_combination (2 * (b : L) * (c : L) + (T + 3379) * (c : L)^2) * ht

/-- Extract the three equations from the actual field square condition. -/
theorem equations {x : ℚ} (hs : IsSquare ((x : L) - T)) :
    ∃ a b c : ℚ, a^2 + 27597267*(2*b*c + 3379*c^2) = x ∧
      2*a*b - 3379*b^2 - 2*1052451*b*c + 27597267*c^2 = -1 ∧
      2*a*c + b^2 - 1052451*c^2 = 0 := by
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨a,b,c,rfl⟩ := expand z
  refine ⟨a,b,c, value_inj ?_⟩
  rw [← value_sq, ← hz]
  simp [value, sub_eq_add_neg]

open MO239499.Nodal WeierstrassCurve WeierstrassCurve.Affine

local notation "W₀" => E 3379 1052451 (-27597267)

private lemma curve {x y : ℚ} (h : (W₀).Nonsingular x y) :
    y^2 = x^3 + 3379*x^2 + 1052451*x - 27597267 := by
  have hh := (equation_iff _ _).mp ((nonsingular_iff _ _).mp h).1
  norm_num [E] at hh
  linarith

/-- The sign of the ordinate does not affect the class modulo doubles. -/
theorem cl_x {x y x' y' : ℚ} (h : (W₀).Nonsingular x y) (h' : (W₀).Nonsingular x' y')
    (he : x = x') : cl (Point.some _ _ h) = cl (Point.some _ _ h') := by
  subst x'
  have hh : (y-y')*(y+y') = 0 := by linear_combination curve h - curve h'
  rcases mul_eq_zero.mp hh with e|e
  · have ee := sub_eq_zero.mp e
    subst y'
    rfl
  · have eq : Point.some _ _ h = -Point.some _ _ h' := by
      rw [Point.neg_some,Point.some.injEq]
      norm_num [E,negY]
      linarith
    rw [eq,map_neg]
    exact neg_eq_of_add_eq_zero_left (pair_zero _)

/-- For a square root a + bθ + cω, the abscissa b/c and ordinate 1/c
give a rational point whose double has abscissa x. -/
theorem of_equations {x y a b c : ℚ} (h : (W₀).Nonsingular x y)
    (h0 : a^2 + 27597267*(2*b*c + 3379*c^2) = x)
    (h1 : 2*a*b - 3379*b^2 - 2*1052451*b*c + 27597267*c^2 = -1)
    (h2 : 2*a*c + b^2 - 1052451*c^2 = 0) : cl (Point.some _ _ h) = 0 := by
  have hc : c ≠ 0 := by
    intro he
    rw [he] at h1 h2
    have hb : b = 0 := by nlinarith
    rw [hb] at h1
    norm_num at h1
  let u := b/c
  have hb : b = u*c := by unfold u; field_simp
  have ha : a = (1052451-u^2)*c/2 := by
    rw [hb] at h2
    apply mul_right_cancel₀ hc
    linear_combination h2 / 2
  rw [ha,hb] at h0 h1
  have hf : (u^3+3379*u^2+1052451*u-27597267)*c^2 = 1 := by
    linear_combination -h1
  have hv : (1/c:ℚ) ≠ 0 := div_ne_zero one_ne_zero hc
  rw [one_div] at hv
  have hp : (W₀).Nonsingular u (1/c) := by
    have e : (1/c)^2 = u^3+3379*u^2+1052451*u-27597267 := by
      rw [div_pow, one_pow, div_eq_iff (pow_ne_zero _ hc)]
      exact hf.symm
    rw [div_pow, one_pow, one_div] at e
    rw [nonsingular_iff,equation_iff]
    norm_num [E]
    constructor
    · linarith
    · right
      intro he
      apply hv
      linarith
  have hy : 1/c ≠ (W₀).negY u (1/c) := by
    norm_num [E,negY]
    intro he
    apply hv
    linarith
  have slope : (W₀).slope u u (1/c) (1/c) = (3*u^2+6758*u+1052451)*c/2 := by
    rw [slope_of_Y_ne rfl hy]
    norm_num [E]
    field_simp
    ring
  have hx : (W₀).addX u u ((W₀).slope u u (1/c) (1/c)) = x := by
    rw [slope,addX]
    norm_num [E]
    linear_combination h0 + (2*u+3379)*hf
  have hcl := pair_zero (Point.some _ _ hp)
  rw [← map_add,Point.add_self_of_Y_ne hy] at hcl
  exact (cl_x h _ hx.symm).trans hcl

/-- A square shift represents the zero class modulo doubling. -/
theorem cl_zero_of_square {x y : ℚ} (h : (W₀).Nonsingular x y)
    (hs : IsSquare ((x : L) - T)) :
    cl (Point.some _ _ h) = 0 := by
  obtain ⟨a, b, c, h0, h1, h2⟩ := equations hs
  exact of_equations h h0 h1 h2

/-- Every affine rational point whose x − θ is a square in the cubic
field is the double of a rational point on the same curve. -/
theorem halve {x y : ℚ} (h : (W₀).Nonsingular x y)
    (hs : IsSquare ((x : L) - T)) :
    ∃ Q : (W₀).Point, Q + Q = Point.some _ _ h :=
  (class_zero _).mp (cl_zero_of_square h hs)

/-- The same implication for the point-class map of the affine bound and
the curve used by the conditional exclusion. -/
theorem halve_of_trivial {x y : ℚ} (h : (model 337).Nonsingular x y)
    (hc : Norm.pointClass x = 1) :
    ∃ Q : (model 337).Point, Q + Q = Point.some x y h := by
  have hs : IsSquare ((x : L) - T) := by
    unfold Norm.pointClass at hc
    rw [show (1 : Norm.Classes) = Norm.classOf 1 from rfl,
      Norm.class_eq_iff_field, Units.val_one, mul_one] at hc
    exact hc
  exact halve h hs

end MO239499.At337.Halve

end
end

-- Chord337.lean
section

/-!
# MO 239499 · Equal square classes at (1,337)

Alienchisel · 1 January 2027 UTC. On ordinarybob’s R3 refined by 1-13rm0d.
Adapt Chord49 following Michael Stoll’s x − θ descent. For distinct
abscissas, evaluate Mathlib’s chord factorization at the cubic root and
use Halve337 on the sum. Treat equal abscissas separately. The final
statement gives a rational half of the difference on Nodal.model 337.
-/

noncomputable section
namespace MO239499.At337.Chord
open scoped NumberField
open MO239499.Nodal MO239499.At337.Cubic
open MO239499.At337.Local (f ne_theta)
open WeierstrassCurve WeierstrassCurve.Affine Polynomial

local notation "W₀" => E 3379 1052451 (-27597267)
local notation "L" => Cubic.K
local notation "ξ" => (theta337 : L)

/-- At the chosen cubic root only the square of the line value survives. -/
theorem evaluate (x y m : ℚ) :
    aeval ξ ((W₀).addPolynomial x y m) =
      (aeval ξ (linePolynomial x y m)) ^ 2 := by
  have hz : f ξ = 0 := Halve.root_in_field
  unfold f at hz
  simp only [addPolynomial, WeierstrassCurve.Affine.polynomial, eval_add, eval_pow,
    eval_sub, eval_mul, eval_X, eval_C, map_add, map_sub, map_pow, map_mul, aeval_X,
    aeval_C]
  norm_num [E]
  linear_combination hz

/-- The product of the three shifts is the square of the chord at θ. -/
theorem product {x y u v : ℚ} (h : (W₀).Nonsingular x y)
    (k : (W₀).Nonsingular u v) (hne : x ≠ u) :
    ((x : L) - ξ) * ((u : L) - ξ) *
      (((W₀).addX x u ((W₀).slope x u y v) : L) - ξ) =
        (aeval ξ (linePolynomial x y ((W₀).slope x u y v))) ^ 2 := by
  rw [← evaluate, addPolynomial_slope ((nonsingular_iff _ _).mp h).1
    ((nonsingular_iff _ _).mp k).1 (fun e => hne e.1)]
  have cast (r : ℚ) : algebraMap ℚ L r = (r : L) := by simp
  simp only [map_neg, map_mul, map_sub, aeval_X, aeval_C, cast]
  ring

/-- Nonzero square factors can be divided out in the field. -/
private theorem cancel_square {a b : L} (ha : a ≠ 0)
    (hs : IsSquare a) (hp : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨w, hw⟩ := hp
  refine ⟨w/z, ?_⟩
  rw [div_mul_div_comm, ← hz, eq_div_iff ha, ← hw, mul_comm]

/-- Equal input square classes force a square shift at their sum. -/
theorem square_sum {x y u v : ℚ} (h : (W₀).Nonsingular x y)
    (k : (W₀).Nonsingular u v) (hne : x ≠ u)
    (hc : Norm.pointClass x = Norm.pointClass u) :
    IsSquare ((((W₀).addX x u ((W₀).slope x u y v) : ℚ) : L) - ξ) := by
  have hs : IsSquare (((x : L) - ξ) * ((u : L) - ξ)) :=
    (Norm.class_eq_iff_field _ _).mp hc
  refine cancel_square (mul_ne_zero (sub_ne_zero.mpr (ne_theta table x))
    (sub_ne_zero.mpr (ne_theta table u))) hs ?_
  exact (isSquare_iff_exists_sq _).mpr ⟨_, product h k hne⟩

/-- Equal square classes of x − θ determine equal classes modulo doubling.
The equal-abscissa case includes opposite points, whose sum is infinity. -/
theorem cl_eq {x y u v : ℚ} (h : (W₀).Nonsingular x y)
    (k : (W₀).Nonsingular u v) (hc : Norm.pointClass x = Norm.pointClass u) :
    cl (Point.some x y h) = cl (Point.some u v k) := by
  by_cases hx : x = u
  · exact Halve.cl_x h k hx
  have hz : cl (Point.some x y h + Point.some u v k) = 0 := by
    rw [Point.add_of_X_ne hx]
    exact Halve.cl_zero_of_square _ (square_sum h k hx hc)
  rw [map_add] at hz
  exact add_right_cancel (hz.trans (pair_zero (Point.some u v k)).symm)

/-- In the original model the difference is twice a rational point. -/
theorem difference_double {x y u v : ℚ} (h : (model 337).Nonsingular x y)
    (k : (model 337).Nonsingular u v) (hc : Norm.pointClass x = Norm.pointClass u) :
    ∃ Q : (model 337).Point, Q + Q = Point.some x y h - Point.some u v k := by
  apply (class_zero _).mp
  rw [map_sub, sub_eq_zero]
  exact cl_eq h k hc

end MO239499.At337.Chord

end
end

-- NodalPairs.lean, the nodal test needed in addition to the five-pair file.
namespace MO239499.Nodal
open WeierstrassCurve WeierstrassCurve.Affine

variable {A B C : ℤ}

/-- At a nodal prime, the duplication numerator has valuation exactly two
at any putative half. Its denominator times the target has valuation at
least three. Cancelling p² exposes the contradiction already modulo p. -/
theorem nodal {p : ℕ} [Fact p.Prime] {x y : ℚ}
    {h : (E A (p*B) ((p:ℤ)^2*C)).Nonsingular x y} {a b : ℤ}
    (he : (b:ℚ)*x = a) (ha : (a:ZMod p) = 0) (hb : (b:ZMod p) ≠ 0)
    (hD : (B:ZMod p)^2 - 4*(A:ZMod p)*C ≠ 0) :
    cl (Point.some x y h) ≠ 0 := by
  intro hd
  obtain ⟨u,v,hc,hq⟩ := half_equation he hd
  unfold F G at hq
  push_cast at hq
  have hu : (u:ZMod p) = 0 := by
    have eq := congrArg (Int.castRingHom (ZMod p)) hq
    simp only [Int.coe_castRingHom] at eq
    push_cast at eq
    simpa [ha,hb,mul_eq_zero] using eq
  have hv : (v:ZMod p) ≠ 0 := by
    intro hz
    obtain ⟨i,j,hij⟩ := hc.map (Int.castRingHom (ZMod p))
    simp [hu,hz] at hij
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
  rw [hk] at hq
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h2 : b*((p:ℤ)^2*k^4 - 2*p*B*k^2*v^2 - 8*p*C*k*v^3 + (B^2-4*A*C)*v^4) =
      a*(4*v*(p*k^3+A*k^2*v+B*k*v^2+C*v^3)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination hq
  have hn := congrArg (Int.castRingHom (ZMod p)) h2
  simp only [Int.coe_castRingHom] at hn
  push_cast at hn
  simp [ha,hb,hv,hD,mul_eq_zero] at hn

end MO239499.Nodal

-- At337.lean
section

/-!
# MO 239499 · The pair (1,337)

The known point P and a putative point T both reduce to the node at
337. Instead of translating there, use the secant at 5. The condition
at 5 only asks that the product be a unit. The group bound from
descent is an explicit hypothesis of the exclusion.

The private secant and four-element lemmas are copied from NodalPairs.
-/

namespace MO239499.At337
open MO239499.Nodal WeierstrassCurve WeierstrassCurve.Affine

local instance prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance prime337 : Fact (Nat.Prime 337) := ⟨by norm_num⟩

variable {A B C : ℤ}

private lemma secant {X Y d a b : ℤ} {x y : ℚ}
    (ha : (d:ℚ)^2*x = a) (hb : (d:ℚ)^3*y = b)
    (hd : d ≠ 0) (hn : (X:ℚ) ≠ x) :
    (↑(bot X d a) : ℚ) * (E A B C).addX X x ((E A B C).slope X x Y y) =
      ↑(top A X Y d a b) := by
  rw [addX,slope_of_X_ne hn]
  unfold top bot
  push_cast
  rw [← ha,← hb]
  norm_num [E]
  field_simp
  ring

private lemma four {C : Type} [Zero C] {p q r : C}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ f : Fin 4 → C, Function.Injective f := by
  refine ⟨![0,p,q,r],?_⟩
  intro i j e
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (hp e).elim | exact (hp.symm e).elim
  | exact (hq e).elim | exact (hq.symm e).elim
  | exact (hr e).elim | exact (hr.symm e).elim
  | exact (hpq e).elim | exact (hpq.symm e).elim
  | exact (hpr e).elim | exact (hpr.symm e).elim
  | exact (hqr e).elim | exact (hqr.symm e).elim

def P : (model 337).Point :=
  Point.some (9365220901/2802276) (1314793933724933/4691010024)
    (by norm_num [nonsingular_iff,equation_iff,model,E])

/-- The known point has x = 1 modulo 5. -/
theorem known : cl P ≠ 0 := by
  unfold P
  apply auxiliary (m := 5) (a := 9365220901) (b := 2802276) (by norm_num)
  · decide +kernel
  · decide +kernel

/-- The square and the unit condition force T to reduce to (4,0). -/
theorem residues {s n : ℤ} (he : Square 337 s n)
    (hu : (4+(n:ZMod 5)^2) ≠ 0) :
    (s:ZMod 5) = 2 ∧ (n:ZMod 5) = 0 := by
  unfold Square at he
  have h := congrArg (Int.castRingHom (ZMod 5)) he
  simp only [Int.coe_castRingHom] at h
  push_cast at h
  exact (show ∀ a b : ZMod 5, 4+b^2 = (36*a+1)*(4*a+1)*(4*a*337+1) →
    4+b^2 ≠ 0 → a = 2 ∧ b = 0 by decide +kernel) _ _ h hu

/-- At x = 4 the secant through P is defined modulo 5. Its output
abscissa is 2, which also has no preimage under duplication. -/
theorem translate5 {X Y : ℤ} (hT : (model 337).Nonsingular X Y)
    (hx : (X:ZMod 5) = 4) (hy : (Y:ZMod 5) = 0) :
    cl (Point.some (X:ℚ) (Y:ℚ) hT + P) ≠ 0 := by
  have hn : (X:ℚ) ≠ 9365220901/2802276 := by
    intro e
    have ee : (2802276:ℚ)*X = 9365220901 := by rw [e]; norm_num
    have ez : 2802276*X = 9365220901 := by exact_mod_cast ee
    have hm := congrArg (Int.castRingHom (ZMod 5)) ez
    simp only [Int.coe_castRingHom] at hm
    push_cast at hm
    rw [hx] at hm
    exact (by decide +kernel : (2802276:ZMod 5)*4 ≠ 9365220901) hm
  have ha : (1674:ℚ)^2*(9365220901/2802276) = (9365220901:ℤ) := by norm_num
  have hb : (1674:ℚ)^3*(1314793933724933/4691010024) = (1314793933724933:ℤ) := by norm_num
  have hbot : ((bot X 1674 9365220901:ℤ):ZMod 5) = 4 := by
    unfold bot
    push_cast
    rw [hx]
    decide +kernel
  have htop : ((top (10*(337:ℤ)+9) X Y 1674 9365220901 1314793933724933:ℤ):ZMod 5) = 3 := by
    unfold top
    push_cast
    rw [hx,hy]
    decide +kernel
  unfold P
  rw [Point.add_of_X_ne hn]
  apply auxiliary (m := 5) (a := top (10*(337:ℤ)+9) X Y 1674 9365220901 1314793933724933)
    (b := bot X 1674 9365220901)
  · exact secant (d := 1674) ha hb (by decide) hn
  · rw [hbot]; decide
  · rw [hbot,htop]; decide +kernel

/-- An integer solution away from 5 forces four rational classes. -/
theorem four337 {s n : ℤ} (he : Square 337 s n)
    (hu : (4+(n:ZMod 5)^2) ≠ 0) :
    ∃ f : Fin 4 → Classes (model 337), Function.Injective f := by
  obtain ⟨hs5,hn5⟩ := residues he hu
  unfold Square at he
  have hn : n ≠ 0 := by
    intro hn
    have hh := congrArg (Int.castRingHom (ZMod 2)) he
    simp only [Int.coe_castRingHom] at hh
    rw [hn] at hh
    push_cast at hh
    rw [show (4:ZMod 2) = 0 by decide, show (36:ZMod 2) = 0 by decide] at hh
    simp at hh
  let X : ℤ := 36*337*s
  let Y : ℤ := 9*337*n
  have hy0 : (Y:ℚ) ≠ 0 := by
    have hy : Y ≠ 0 := mul_ne_zero (by decide) hn
    exact_mod_cast hy
  have hT : (model 337).Nonsingular X Y := by
    have eq : Y^2 = X^3+3379*X^2+1052451*X-27597267 := by
      unfold X Y
      push_cast at he
      linear_combination (3033:ℤ)^2 * he
    have eq' := congrArg (Int.castRingHom ℚ) eq
    simp only [Int.coe_castRingHom] at eq'
    push_cast at eq'
    rw [nonsingular_iff,equation_iff]
    norm_num [model,E]
    constructor
    · linarith
    · right; intro h0; apply hy0; linarith
  let T := Point.some (X:ℚ) (Y:ℚ) hT
  have ht : cl T ≠ 0 := by
    apply nodal (p := 337) (A := 10*(337:ℤ)+9) (B := 9*((337:ℤ)+10)) (C := -243)
      (a := X) (b := 1) (by simp)
    · unfold X
      push_cast
      rw [show (12132:ZMod 337) = 0 by decide +kernel, zero_mul]
    · simp
    · decide +kernel
  have hp := known
  have hsum : cl T + cl P ≠ 0 := by
    rw [← map_add]
    apply translate5 hT
    · unfold X
      push_cast
      rw [hs5]
      decide +kernel
    · unfold Y
      push_cast
      rw [hn5,mul_zero]
  refine four ht hp hsum ?_ ?_ ?_
  · intro eq
    exact hsum (by rw [eq,pair_zero])
  · intro eq
    exact hp (add_left_cancel (show cl T + cl P = cl T + 0 by rw [add_zero]; exact eq.symm))
  · intro eq
    exact ht (add_right_cancel (show cl T + cl P = 0 + cl P by rw [zero_add]; exact eq.symm))

theorem exclude337 (bound : DescentBound 337) {s n : ℤ}
    (hu : (4+(n:ZMod 5)^2) ≠ 0) (he : Square 337 s n) : False :=
  no_four bound (four337 he hu)

theorem rank_one_exclusion (e : (model 337).Point ≃+ ℤ) {s n : ℤ}
    (hu : (4+(n:ZMod 5)^2) ≠ 0) (he : Square 337 s n) : False :=
  exclude337 (bound_of_rank_one e) hu he

/-- In the original prime branch all three factors exceed 5. -/
theorem unit5 {s n u v : ℕ} (hmin : 17 < s) (hu : u%6 = 1) (hv : v%6 = 1)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) :
    (4+(n:ZMod 5)^2) ≠ 0 := by
  have aux {a : ℕ} (ha : a.Prime) (le : 5 < a) : (a:ZMod 5) ≠ 0 := by
    intro bad
    have := ha.eq_one_or_self_of_dvd 5 ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    omega
  have hbig {w : ℕ} (hw : w%6 = 1) : 5 < 4*s*w+1 := by
    have hh := Nat.mul_le_mul_left (4*s) (show 1 ≤ w by omega)
    omega
  have eq := congrArg (fun k : ℕ => (k:ZMod 5)) he
  have h0 := mul_ne_zero (mul_ne_zero (aux hp (by omega)) (aux hq (hbig hu))) (aux hr (hbig hv))
  push_cast at eq h0
  rw [eq]
  exact h0

/-- The cofactor equation is not needed for this step. -/
theorem extend343 (bound : DescentBound 337) {s n u v : ℕ}
    (hu : u%6 = 1) (hv : v%6 = 1) (h5 : (4+(n:ZMod 5)^2) ≠ 0)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) (old : 337 ≤ u*v) :
    343 ≤ u*v := by
  have h6 : u*v%6 = 1 := by rw [Nat.mul_mod,hu,hv]
  have hne : u*v ≠ 337 := by
    intro hm
    have hh : u = 1 ∨ u = 337 :=
      (Nat.dvd_prime prime337.out).mp ⟨v,hm.symm⟩
    have hs : u+v = 338 := by
      rcases hh with h|h <;> rw [h] at hm ⊢ <;> omega
    have hp : 4+n^2 = (36*s+1)*(4*s+1)*(4*s*337+1) := by
      calc
        _ = _ := he
        _ = (36*s+1)*(16*s^2*(u*v)+4*s*(u+v)+1) := by ring
        _ = _ := by rw [hs,hm]; ring
    apply exclude337 bound (s := s) (n := n)
    · push_cast; exact h5
    · unfold Square; exact_mod_cast hp
  omega

theorem prime_branch (bound : DescentBound 337) {s n u v : ℕ}
    (hmin : 17 < s) (hu : u%6 = 1) (hv : v%6 = 1)
    (hp : (36*s+1).Prime) (hq : (4*s*u+1).Prime) (hr : (4*s*v+1).Prime)
    (he : 4+n^2 = (36*s+1)*(4*s*u+1)*(4*s*v+1)) (old : 337 ≤ u*v) :
    343 ≤ u*v :=
  extend343 bound hu hv (unit5 hmin hu hv hp hq hr he) he old

end MO239499.At337

end
