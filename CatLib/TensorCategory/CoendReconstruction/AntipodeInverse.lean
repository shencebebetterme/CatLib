/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:46:48 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.AntipodeMap

/-! # The inverse to transposition on the coend

Using the other duality reverses the coefficient formula. Uniqueness of
duals makes the resulting inverse independent of the chosen pairings.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]
    [∀ X, FiniteDimensional k (F.obj X)] [LeftRigidCategory C]

/-- Transpose using EGNO's right duals. -/
def inverseAntipode : Coend F →ₗ[k] Coend F :=
  liftCoeff F (fun Y => (bilinear F (ᘁY)).flip.compl₁₂
    (fiberFormFlip F (ᘁY) Y).symm.toLinearMap (fiberForm F (ᘁY) Y).toLinearMap) (by
      intro Y Z f φ y
      obtain ⟨z, rfl⟩ := (fiberFormFlip F (ᘁZ) Z).surjective φ
      have e (v : F.obj Y) (w : F.obj (ᘁZ)) :
          fiberForm F (ᘁY) Y v ((F.map (ᘁf)).hom w) =
            fiberForm F (ᘁZ) Z ((F.map f).hom v) w :=
        (fiberForm_natural F (ᘁf) f (leftAdjointMate_comp_evaluation f).symm v w).symm
      have h₁ : (F.map f).hom.dualMap (fiberFormFlip F (ᘁZ) Z z) =
          fiberFormFlip F (ᘁY) Y ((F.map (ᘁf)).hom z) :=
        LinearMap.ext fun v => (e v z).symm
      have h₂ : fiberForm F (ᘁZ) Z ((F.map f).hom y) =
          (F.map (ᘁf)).hom.dualMap (fiberForm F (ᘁY) Y y) :=
        LinearMap.ext fun w => (e y w).symm
      change coeff F (ᘁY) (fiberForm F (ᘁY) Y y)
        ((fiberFormFlip F (ᘁY) Y).symm ((F.map f).hom.dualMap (fiberFormFlip F (ᘁZ) Z z))) =
        coeff F (ᘁZ) (fiberForm F (ᘁZ) Z ((F.map f).hom y))
          ((fiberFormFlip F (ᘁZ) Z).symm (fiberFormFlip F (ᘁZ) Z z))
      rw [h₁, h₂, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, relation])

theorem inverseAntipode_coeff (Y : C) (φ : Dual k (F.obj Y)) (y : F.obj Y) :
    inverseAntipode F (coeff F Y φ y) =
      coeff F (ᘁY) (fiberForm F (ᘁY) Y y) ((fiberFormFlip F (ᘁY) Y).symm φ) :=
  liftCoeff_coeff F _ _ Y φ y

/-- The inverse formula works for any choice of left pairing in Mathlib. -/
theorem inverseAntipode_coeff_pair (X Y : C) [p : ExactPairing X Y] (y : F.obj Y) (x : F.obj X) :
    inverseAntipode F (coeff F Y (fiberFormFlip F X Y x) y) = coeff F X (fiberForm F X Y y) x := by
  obtain ⟨i, ⟨_, cap⟩, _⟩ := existsUnique_leftDualIso p (LeftRigidCategory.leftDual Y).exact
  have eq (v : F.obj Y) (w : F.obj X) :
      fiberForm F X Y v w = fiberForm F (ᘁY) Y v ((F.map i.hom).hom w) := by
    have e := fiberForm_natural F (X := X) (Y := Y) (X' := (ᘁY : C)) (Y' := Y)
      i.hom (𝟙 Y) (by simpa using! cap.symm) v w
    rw [F.map_id] at e
    exact e
  have e₁ : fiberFormFlip F X Y x = fiberFormFlip F (ᘁY) Y ((F.map i.hom).hom x) :=
    LinearMap.ext fun v => eq v x
  have e₂ : fiberForm F X Y y = (F.map i.hom).hom.dualMap (fiberForm F (ᘁY) Y y) :=
    LinearMap.ext fun w => eq y w
  rw [inverseAntipode_coeff, e₁, e₂, LinearEquiv.symm_apply_apply, relation]

variable [RightRigidCategory C]

theorem inverseAntipode_leftInverse : Function.LeftInverse (inverseAntipode F) (antipode F) := by
  suffices e : (inverseAntipode F).comp (antipode F) = LinearMap.id from
    fun z => LinearMap.congr_fun e z
  apply linear_ext F
  intro X φ x
  obtain ⟨y, rfl⟩ := (fiberForm F X (Xᘁ)).surjective φ
  rw [LinearMap.comp_apply, antipode_coeff_pair, inverseAntipode_coeff_pair, LinearMap.id_apply]

theorem inverseAntipode_rightInverse : Function.RightInverse (inverseAntipode F) (antipode F) := by
  suffices e : (antipode F).comp (inverseAntipode F) = LinearMap.id from
    fun z => LinearMap.congr_fun e z
  apply linear_ext F
  intro Y φ y
  obtain ⟨x, rfl⟩ := (fiberFormFlip F (ᘁY) Y).surjective φ
  rw [LinearMap.comp_apply, inverseAntipode_coeff_pair, antipode_coeff_pair, LinearMap.id_apply]

/-- EGNO 5.4.1(3). Both dualities make the coend antipode bijective, even
for an infinite-dimensional coend. -/
theorem antipode_bijective : Function.Bijective (antipode F) :=
  ⟨(inverseAntipode_leftInverse F).injective, (inverseAntipode_rightInverse F).surjective⟩

end CatLib.MatrixCoefficient
