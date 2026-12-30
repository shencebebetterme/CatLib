/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:27:10 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.TensorCategory.Basic
public import CatLib.FusionRing.Dimension.SignedCharacter

/-! # The fusion subcategory on which a complex character attains the positive character -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (χ : GrothendieckRing C →+* ℂ) (f : GrothendieckRing C →+* ℝ)
    (hf : ∀ i : SimpleClass C, 0 < f (GrothendieckRing.of i.rep))

/-- Duality acts on the values of any complex character by complex conjugation. -/
theorem character_dual_eq_conjugate (χ : GrothendieckRing C →+* ℂ) (i : SimpleClass C) :
    χ (GrothendieckRing.of (i.repᘁ : C)) = conj (χ (GrothendieckRing.of i.rep)) := by
  let d (j : SimpleClass C) := χ (GrothendieckRing.of j.rep)
  have one : d (fusionUnitClass ℂ) = 1 := by
    dsimp only [d]
    rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]
  have prod (j k) : d j*d k = ∑ l, (fusionMultiplicity ℂ j.rep k.rep l.rep : ℂ)*d l := by
    dsimp only [d]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  let := simple_rightDual ℂ i.rep
  exact (congrArg χ (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C)))).symm.trans
    (fusionCharacter_dual_conj d one prod i)

/-- The dual class representative has the conjugate character value. -/
theorem character_dualClass_eq_conjugate (χ : GrothendieckRing C →+* ℂ) (i : SimpleClass C) :
    χ (GrothendieckRing.of (fusionDualClass ℂ i).rep) = conj (χ (GrothendieckRing.of i.rep)) := by
  rw [GrothendieckRing.of_iso (fusionDualClassRepIso ℂ i)]
  exact character_dual_eq_conjugate χ i

private theorem character_eval_sum {R : Type*} [CommRing R] (φ : GrothendieckRing C →+* R)
    (X : C) : φ (GrothendieckRing.of X) = ∑ i : SimpleClass C,
      (Module.finrank ℂ (i.rep ⟶ X) : R) * φ (GrothendieckRing.of i.rep) := by
  rw [GrothendieckRing.of_eq_sum_simples ℂ X]
  simp [zsmul_eq_mul]

include hf

/-- Every character value on an actual object lies in the disk of radius its positive dimension. -/
theorem norm_character_le_positive (X : C) :
    ‖χ (GrothendieckRing.of X)‖ ≤ f (GrothendieckRing.of X) := by
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  let d (i : SimpleClass C) := f (GrothendieckRing.of i.rep)
  let a (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have mult {R : Type} [CommRing R] (φ : GrothendieckRing C →+* R) (i j : SimpleClass C) :
      φ (GrothendieckRing.of i.rep) * φ (GrothendieckRing.of j.rep) =
        ∑ k, (N i j k : R) * φ (GrothendieckRing.of k.rep) := by
    rw [← map_mul, ← GrothendieckRing.of_tensor, character_eval_sum φ]
    rfl
  have unit : a (fusionUnitClass ℂ) = 1 := by
    dsimp [a]
    rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]
  have bound (i) : ‖a i‖ ≤ d i :=
    SignedDimension.norm_le N (fun i j k => (N i j k : ℤ)) d (by intros; simp) hf (mult f) a
      ⟨fusionUnitClass ℂ, unit.trans_ne one_ne_zero⟩ (by simpa using mult χ) i
  rw [character_eval_sum χ X, character_eval_sum f X]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [norm_mul, Complex.norm_natCast] using
    mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg (Module.finrank ℂ (i.rep ⟶ X)))

/-- The real part of a character value on an actual object is bounded by its positive dimension. -/
theorem re_character_le_positive (X : C) :
    (χ (GrothendieckRing.of X)).re ≤ f (GrothendieckRing.of X) :=
  (Complex.re_le_norm _).trans (norm_character_le_positive χ f hf X)

/-- Attaining the maximum real part forces the character value itself to be the positive dimension. -/
theorem re_character_eq_positive_iff (X : C) :
    (χ (GrothendieckRing.of X)).re = f (GrothendieckRing.of X) ↔
      χ (GrothendieckRing.of X) = (f (GrothendieckRing.of X) : ℂ) := by
  let z := χ (GrothendieckRing.of X)
  let d := f (GrothendieckRing.of X)
  change z.re = d ↔ z = (d : ℂ)
  have bound : ‖z‖ ≤ d := norm_character_le_positive χ f hf X
  constructor
  · intro eq
    apply Complex.ext eq
    have re : 0 ≤ z.re := eq ▸ (norm_nonneg _).trans bound
    exact Complex.abs_re_eq_norm.mp ((abs_of_nonneg re).trans ((Complex.re_le_norm z).antisymm (eq ▸ bound)))
  · intro eq
    exact congrArg Complex.re eq

/-- Equality on an object holds precisely when it holds on each simple constituent. -/
theorem character_eq_positive_iff_constituents (X : C) :
    χ (GrothendieckRing.of X) = (f (GrothendieckRing.of X) : ℂ) ↔
      ∀ i : SimpleClass C, (∃ g : i.rep ⟶ X, g ≠ 0) →
        χ (GrothendieckRing.of i.rep) = (f (GrothendieckRing.of i.rep) : ℂ) := by
  let m (i : SimpleClass C) := Module.finrank ℂ (i.rep ⟶ X)
  let gap (i : SimpleClass C) := f (GrothendieckRing.of i.rep) - (χ (GrothendieckRing.of i.rep)).re
  have nonneg (i) : 0 ≤ gap i := sub_nonneg.mpr (re_character_le_positive χ f hf i.rep)
  have total : f (GrothendieckRing.of X) - (χ (GrothendieckRing.of X)).re =
      ∑ i : SimpleClass C, (m i : ℝ) * gap i := by
    rw [character_eval_sum χ X, character_eval_sum f X, Complex.re_sum]
    simp [m, gap, mul_sub, Finset.sum_sub_distrib, Complex.mul_re]
  rw [← re_character_eq_positive_iff χ f hf X]
  constructor
  · intro eq i occurs
    have sumzero : (∑ j : SimpleClass C, (m j : ℝ) * gap j) = 0 := by linarith [total]
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg (m j)) (nonneg j))).mp
      sumzero i (Finset.mem_univ i)
    have pos : 0 < m i := Module.finrank_pos_iff_exists_ne_zero.mpr occurs
    have gi := (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr pos.ne')
    exact (re_character_eq_positive_iff χ f hf i.rep).mp (sub_eq_zero.mp gi).symm
  · intro h
    have sumzero : (∑ i : SimpleClass C, (m i : ℝ) * gap i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases z : m i = 0
      · simp [z]
      · have eq := (re_character_eq_positive_iff χ f hf i.rep).mpr
          (h i (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z)))
        simp [gap, eq]
    linarith [total]

/-- The simple classes attaining the positive character generate a full fusion subcategory. -/
def characterEqualityClasses : ClosedSimpleClasses ℂ C where
  mem i := χ (GrothendieckRing.of i.rep) = (f (GrothendieckRing.of i.rep) : ℂ)
  unit := by
    rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit]
    simp
  dual i eq := by
    let F := Complex.ofRealHom.comp f
    change χ _ = F _
    rw [GrothendieckRing.of_iso (fusionDualClassRepIso ℂ i),
      character_dual_eq_conjugate χ, character_dual_eq_conjugate F]
    exact congrArg (starRingEnd ℂ) eq
  mul i j l hi hj mult := by
    apply (character_eq_positive_iff_constituents χ f hf (i.rep ⊗ j.rep)).mp _ l
      (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero mult))
    rw [GrothendieckRing.of_tensor, map_mul, map_mul, hi, hj, Complex.ofReal_mul]

/-- The objects of the equality subcategory are exactly those attaining equality. -/
theorem characterEqualityClasses_property (X : C) :
    (characterEqualityClasses χ f hf).property X ↔
      χ (GrothendieckRing.of X) = (f (GrothendieckRing.of X) : ℂ) :=
  (character_eq_positive_iff_constituents χ f hf X).symm

/-- The equality subcategory contains every simple exactly when the two characters coincide. -/
theorem characterEqualityClasses_all_iff :
    (∀ i, (characterEqualityClasses χ f hf).mem i) ↔ χ = Complex.ofRealHom.comp f := by
  constructor
  · intro all
    apply GrothendieckRing.ringHom_ext
    intro X
    exact (character_eq_positive_iff_constituents χ f hf X).mpr fun i _ => all i
  · intro eq i
    change χ _ = (f _ : ℂ)
    rw [eq]
    rfl

end CatLib
