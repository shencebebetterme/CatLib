/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:31:14 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Basic
public import CatLib.TensorCategory.Ribbon.RibbonTrace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Standard solutions of duality on simple objects

An exact pairing supplies a cup and a cap. Their daggers give the opposite
pairing. The two ways of closing a simple endomorphism agree once the cup and
cap have been rescaled to have the same squared length.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CatLib

universe v u

namespace UnitaryMonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C]

@[simp] theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, tensor_dagger, DaggerCategory.dagger_id, id_tensorHom]

@[simp] theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    dagger (f ▷ Z) = dagger f ▷ Z := by
  rw [← tensorHom_id, tensor_dagger, DaggerCategory.dagger_id, tensorHom_id]

end UnitaryMonoidalCategory

namespace DualitySolution

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {X Y : C} (p : ExactPairing X Y)

/-- Taking adjoints of the cap and cup gives duality in the other order. -/
@[instance_reducible] def adjoint : ExactPairing Y X where
  coevaluation' := dagger p.evaluation'
  evaluation' := dagger p.coevaluation'
  coevaluation_evaluation' := by
    have a := UnitaryMonoidalCategory.associator_unitary X Y X
    have l := UnitaryMonoidalCategory.leftUnitor_unitary X
    have r := UnitaryMonoidalCategory.rightUnitor_unitary X
    simpa only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft,
      UnitaryMonoidalCategory.dagger_whiskerRight, show dagger (α_ X Y X).hom = _ from a,
      show dagger (λ_ X).hom = _ from l, show dagger (ρ_ X).inv = _ from r.symm,
      Iso.symm_inv, Category.assoc] using congrArg dagger p.evaluation_coevaluation'
  evaluation_coevaluation' := by
    have a := UnitaryMonoidalCategory.associator_unitary Y X Y
    have l := UnitaryMonoidalCategory.leftUnitor_unitary Y
    have r := UnitaryMonoidalCategory.rightUnitor_unitary Y
    simpa only [DaggerCategory.dagger_comp, UnitaryMonoidalCategory.dagger_whiskerLeft,
      UnitaryMonoidalCategory.dagger_whiskerRight, show dagger (α_ Y X Y).inv = _ from a.symm,
      show dagger (ρ_ Y).hom = _ from r, show dagger (λ_ Y).inv = _ from l.symm,
      Iso.symm_inv, Category.assoc] using congrArg dagger p.coevaluation_evaluation'

/-- Close an endomorphism using the cup and its adjoint. -/
def cupClosure (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  p.coevaluation' ≫ f ▷ Y ≫ dagger p.coevaluation'

/-- Close an endomorphism using the cap and its adjoint. -/
def capClosure (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  dagger p.evaluation' ≫ Y ◁ f ≫ p.evaluation'

/-- A standard solution gives the same scalar closure on either side. -/
def IsStandard : Prop := ∀ f : X ⟶ X, cupClosure p f = capClosure p f

end Dagger

section Fusion

variable {C : Type u} [Category.{v} C] [UnitaryFusionCategory C] {X Y : C}
  (p : ExactPairing X Y)

/-- Rescaling the cup and inversely rescaling the cap preserves the snake identities. -/
@[instance_reducible] def rescale (z : ℂˣ) : ExactPairing X Y where
  coevaluation' := (z : ℂ) • p.coevaluation'
  evaluation' := ((z⁻¹ : ℂˣ) : ℂ) • p.evaluation'
  coevaluation_evaluation' := by
    simpa [Linear.comp_smul, Linear.smul_comp, smul_smul] using p.coevaluation_evaluation'
  evaluation_coevaluation' := by
    simpa [Linear.comp_smul, Linear.smul_comp, smul_smul] using p.evaluation_coevaluation'

/-- On a simple object, checking equality of the two closures on the identity
suffices for standardness. -/
theorem isStandard_of_id [Simple X] (h : cupClosure p (𝟙 X) = capClosure p (𝟙 X)) :
    IsStandard p := by
  intro f
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id ℂ f
  rw [← hz]
  simpa [cupClosure, capClosure, Linear.comp_smul, Linear.smul_comp]
    using congrArg (z • ·) h

/-- Rescale the cup by the positive real `√(d / a)`, and the cap inversely.
A cup of squared length `a` then has squared length `d`. -/
abbrev normalized (a d : ℝ) (ha : 0 < a) (hd : 0 < d) : ExactPairing X Y :=
  rescale p (Units.mk0 (Real.sqrt (d / a) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hd ha)).ne'))

/-- Suppose the squared lengths of the cup and cap are `a` and `b`, and their
product is the square of the desired positive dimension `d`. A positive real
rescaling then gives a standard solution with both closures equal to `d`.
This applies in particular when a ribbon trace computes the positive `d`. -/
theorem standard_rescale_of_closures [Simple X] (a b d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hprod : a * b = d ^ 2)
    (hcup : cupClosure p (𝟙 X) = (a : ℂ) • 𝟙 (𝟙_ C))
    (hcap : capClosure p (𝟙 X) = (b : ℂ) • 𝟙 (𝟙_ C)) :
    let q := normalized p a d ha hd
    IsStandard q ∧ cupClosure q (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      capClosure q (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) := by
  let t := Real.sqrt (d / a)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hd ha)
  have ht₂ : t ^ 2 = d / a := Real.sq_sqrt (div_pos hd ha).le
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let z := Units.mk0 (t : ℂ) ht'
  have A : t * (t * a) = d := by
    rw [← mul_assoc, ← sq, ht₂, div_mul_cancel₀ _ ha.ne']
  have B : t⁻¹ * (t⁻¹ * b) = d := by
    have e : b = t ^ 2 * d := by field_simp [ht₂, ha.ne']; nlinarith
    rw [e]; field_simp [ht.ne']
  have star_t : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal _
  have cup : cupClosure (rescale p z) (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) := by
    change ((t : ℂ) • p.coevaluation') ≫ (𝟙 X) ▷ Y ≫ dagger ((t : ℂ) • p.coevaluation') = _
    rw [CStarCategory.dagger_smul, star_t, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, ← cupClosure, hcup, smul_smul, smul_smul]
    congr 1
    exact_mod_cast (by simpa only [mul_assoc] using A)
  have cap : capClosure (rescale p z) (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) := by
    change dagger ((t : ℂ)⁻¹ • p.evaluation') ≫ Y ◁ 𝟙 X ≫ ((t : ℂ)⁻¹ • p.evaluation') = _
    rw [CStarCategory.dagger_smul, star_inv₀, star_t, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, ← capClosure, hcap, smul_smul, smul_smul]
    congr 1
    exact_mod_cast (by simpa only [mul_assoc] using B)
  exact ⟨isStandard_of_id _ (cup.trans cap.symm), cup, cap⟩

/-- If the product of the two squared lengths is `d ^ 2`, a standard
pairing on the same objects has both identity closures equal to the positive `d`. -/
theorem exists_standard_of_closures [Simple X] (a b d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hprod : a * b = d ^ 2)
    (hcup : cupClosure p (𝟙 X) = (a : ℂ) • 𝟙 (𝟙_ C))
    (hcap : capClosure p (𝟙 X) = (b : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ q : ExactPairing X Y, IsStandard q ∧
      cupClosure q (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      capClosure q (𝟙 X) = (d : ℂ) • 𝟙 (𝟙_ C) :=
  ⟨normalized p a d ha hd, standard_rescale_of_closures p a b d ha hd hprod hcup hcap⟩

/-- On a simple object a standard solution of the correct ribbon dimension computes
the ribbon trace of every endomorphism by either of its dagger closures. -/
theorem closures_eq_ribbonTrace [BraidedCategory C] (r : RibbonStructure C) [Simple X]
    (hs : IsStandard p) (hd : cupClosure p (𝟙 X) = (r.trace (𝟙 X)).asHom) (f : X ⟶ X) :
    cupClosure p f = (r.trace f).asHom ∧ capClosure p f = (r.trace f).asHom := by
  suffices h : cupClosure p f = (r.trace f).asHom from ⟨h, (hs f).symm.trans h⟩
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id ℂ f
  rw [← hz]
  change cupClosure p (z • 𝟙 X) = r.traceLinear ℂ X (z • 𝟙 X)
  rw [map_smul]
  exact (show cupClosure p (z • 𝟙 X) = z • cupClosure p (𝟙 X) by
    simp [cupClosure, Linear.comp_smul, Linear.smul_comp]).trans (congrArg (z • ·) hd)

end Fusion

end DualitySolution
end CatLib
