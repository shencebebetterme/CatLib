/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:05:26 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PivotDescent
public import CatLib.FusionCategory.Sphericalization.MarkedGrading
public import CatLib.FusionCategory.Dimension.PivotalSlope

/-! # Pivots as characters of the marked group

Compare the pullback pivot with the tautological pivot, then evaluate
their ratio on universal degrees. The sign condition cuts out precisely
the characters descending to pivots on the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- All pivots upstairs are parameterized relative to the tautological one. -/
def coverCharacterEquiv : PivotalStructure (Cover C) ≃ (Abelianization (markedGroup C) →* ℂˣ) :=
  (coverPivotal C).parameterize.symm.trans
    ((TensorIdentityAut.characterEquiv ℂ (IsMultifusionCategory.semisimple ℂ)).toEquiv.trans
      Abelianization.lift)

variable {C}

/-- The character value compares the two pivot components on any object
isomorphic to the simple representative. -/
theorem coverCharacter_component (q : PivotalStructure (Cover C)) (i : SimpleClass (Cover C))
    {A : Cover C} (e : i.rep ≅ A) :
    (component q A).hom = (coverCharacterEquiv C q (abDegree C i) : ℂ) • A.lift.1.hom := by
  let s := (coverPivotal C).ratio q
  let z : ℂ := coverCharacterEquiv C q (abDegree C i)
  have scalar : s.app i.rep = z • 𝟙 i.rep :=
    TensorIdentityAut.characterEquiv_spec ℂ (IsMultifusionCategory.semisimple ℂ) s i
  have h : s.app A = z • 𝟙 A := by
    apply (cancel_epi e.hom).mp
    rw [s.naturality, scalar, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have t : q.iso.hom.app A = z • (coverPivotal C).iso.hom.app A := by
    have eq := h =≫ (coverPivotal C).iso.hom.app A
    change (q.iso.hom.app A ≫ (coverPivotal C).iso.inv.app A) ≫ _ = _ at eq
    rwa [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Linear.smul_comp,
      Category.id_comp] at eq
  exact congrArg Subtype.val t

theorem coverCharacter_sign_iff (q : PivotalStructure (Cover C)) :
    (component q (signObject C)).hom = doubleDualUnit.hom ↔
      coverCharacterEquiv C q (signMark C) = -1 := by
  let z := coverCharacterEquiv C q (signMark C)
  rw [coverCharacter_component q _ (signRepIso C)]
  change (z : ℂ) • ((-1 : ℂ) • (lift C (𝟙_ C)).1.hom) = _ ↔ z = -1
  rw [lift_unit, smul_smul]
  constructor
  · intro h
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    have nz : (doubleDualUnit (C := C)).hom ≠ 0 := fun hz =>
      id_nonzero (𝟙_ C) (by rw [← doubleDualUnit.hom_inv_id, hz, Limits.zero_comp])
    have hz := smul_left_injective ℂ nz (h.trans (one_smul ℂ _).symm)
    apply Units.ext
    change (z : ℂ) = (-1 : ℂ)
    simpa only [mul_neg_one, neg_eq_iff_eq_neg] using hz
  · intro hz
    simp [hz]

variable (C)

/-- Pivots on the original category correspond to characters detecting the mark. -/
def pivotCharacterEquiv : PivotalStructure C ≃
    {χ : Abelianization (markedGroup C) →* ℂˣ // χ (signMark C) = -1} :=
  (pivotDescentEquiv C).trans
    ((coverCharacterEquiv C).subtypeEquiv (fun q => coverCharacter_sign_iff q))

/-- Either of the two normalized comparisons, with the base fixed. -/
def signedLift (b : Bool) (i : SimpleClass C) :
    NormalizedLift i.rep ((SphericalCover.fourthSquare (comparison (C := C))).app i.rep) :=
  if b then (lift C i.rep).opposite else lift C i.rep

/-- The scalar relation for either of the two lifts of a simple. -/
theorem pivotCharacter_component (p : PivotalStructure C) (b : Bool) (i : SimpleClass C) :
    p.iso.hom.app i.rep =
      ((pivotCharacterEquiv C p).1 (abDegree C (simpleClasses C (b,i))) : ℂ) •
        (signedLift C b i).1.hom := by
  cases b with
  | false => exact coverCharacter_component (liftPivot p) _ (signedObjectIso C false i)
  | true => exact coverCharacter_component (liftPivot p) _ (signedObjectIso C true i)

/-- The normalized square is the canonical fourth dual. Scaling a lift
by `z` therefore multiplies the pivot square by `z²`. -/
theorem pivotalSlope_of_scale (p : PivotalStructure C) (i : SimpleClass C)
    (f : NormalizedLift i.rep ((SphericalCover.fourthSquare (comparison (C := C))).app i.rep))
    (z : ℂ) (h : p.iso.hom.app i.rep = z • f.1.hom) :
    pivotalSlope ℂ p i = (z ^ 2)⁻¹ := by
  let q := SphericalCover.fourthSquare p.iso
  let δ := canonicalFourthDual (C := C) ℂ
  have eq : q.hom.app i.rep = z ^ 2 • δ.hom.app i.rep := by
    dsimp only [q, δ]
    rw [SphericalCover.fourthSquare_hom, h, sq_scale, f.2,
      canonicalFourthDual_eq_square ℂ comparison (fun j => balanced_simple j.rep)]
    rfl
  have aut : z ^ 2 • (pivotalSlopeAut ℂ p).app i.rep = 𝟙 i.rep := by
    change z ^ 2 • (δ.hom.app i.rep ≫ q.inv.app i.rep) = 𝟙 _
    rw [← Linear.smul_comp, ← eq]
    exact q.hom_inv_id_app _
  rw [pivotalSlopeAut_app, smul_smul] at aut
  have hmul := smul_left_injective ℂ (id_nonzero i.rep) (aut.trans (one_smul ℂ _).symm)
  exact eq_inv_of_mul_eq_one_right hmul

/-- The slope is the inverse square of the character on either lift. -/
theorem pivotalSlope_eq_character (p : PivotalStructure C) (b : Bool) (i : SimpleClass C) :
    pivotalSlope ℂ p i =
      (((pivotCharacterEquiv C p).1 (abDegree C (simpleClasses C (b,i))) : ℂ) ^ 2)⁻¹ :=
  pivotalSlope_of_scale C p i (signedLift C b i) _ (pivotCharacter_component C p b i)

/-- Universal degrees are represented by simples, so a slope power is
trivial exactly when the corresponding character power is trivial. -/
theorem slope_pow_iff (p : PivotalStructure C) (m : ℕ) :
    (∀ i, pivotalSlope ℂ p i ^ m = 1) ↔
      ∀ x, (pivotCharacterEquiv C p).1 x ^ (2 * m) = 1 := by
  have rel (b : Bool) (i : SimpleClass C) :
      pivotalSlope ℂ p i ^ m = 1 ↔
      (pivotCharacterEquiv C p).1 (abDegree C (simpleClasses C (b,i))) ^ (2 * m) = 1 := by
    rw [pivotalSlope_eq_character C p b i, inv_pow, inv_eq_one, ← pow_mul,
      ← Units.val_pow_eq_pow_val, ← Units.val_one (α := ℂ), Units.val_inj]
  constructor
  · intro h x
    obtain ⟨a, rfl⟩ := abDegree_surjective C x
    obtain ⟨⟨b,i⟩, rfl⟩ := (simpleClasses C).surjective a
    exact (rel b i).mp (h i)
  · exact fun h i => (rel false i).mpr (h _)

end CatLib.BalancedCover
