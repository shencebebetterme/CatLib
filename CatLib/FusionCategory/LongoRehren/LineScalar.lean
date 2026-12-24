/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:44:51 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Cup
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.TensorCategory.Condensation.SchurScalar

/-! # Scalar endomorphisms of a pair of conjugate simples
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory CatLib.Unitary
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

/-- The matrix-model C*-structure works for arbitrary hom universes. -/
@[instance_reducible] def cstar (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    CStarCategory (Mat_ (Pairs C)) := by
  let : ∀ X Y : Pairs C, FiniteDimensional ℂ (X ⟶ Y) := fun X Y =>
    inferInstanceAs (FiniteDimensional ℂ ((X.left ⟶ Y.left) ⊗[ℂ] (X.right ⟶ Y.right)))
  let : ∀ U V : Mat_ (Pairs C), FiniteDimensional ℂ (U ⟶ V) := fun U V =>
    inferInstanceAs (FiniteDimensional ℂ (∀ i j, U.X i ⟶ V.X j))
  exact ((DaggerFrame.ofFusion C).tensor (DaggerFrame.ofFusion (Conjugate C))).matrixFrame.cstar

theorem bar_simple (S : C) [Simple S] : Simple (bar S) := inferInstanceAs (Simple S)

attribute [local instance] bar_simple simpleUnit
open LinearTensorProduct

def lineScalar (S : C) [Simple S] : (line S ⟶ line S) ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr (Semisimple.simpleScalar ℂ S)
    (Semisimple.simpleScalar ℂ (bar S))).trans (TensorProduct.lid ℂ ℂ)

theorem lineScalar_restore (S : C) [Simple S] (f : line S ⟶ line S) :
    lineScalar S f • 𝟙 (line S) = f := by
  induction f using hom_induction with
  | add f g h k => rw [map_add,add_smul,h,k]
  | tmul f g =>
    change (Semisimple.simpleScalar ℂ S f * Semisimple.simpleScalar ℂ (bar S) g) •
      (𝟙 S ⊗ₜ[ℂ] 𝟙 (bar S)) = f ⊗ₜ[ℂ] g
    rw [mul_smul,← TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      Semisimple.simpleScalar_smul_id,Semisimple.simpleScalar_smul_id]

theorem lineScalar_id (S : C) [Simple S] (z : ℂ) : lineScalar S (z • 𝟙 (line S)) = z := by
  have e := lineScalar_restore S ((lineScalar S).symm z)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [e,LinearEquiv.apply_symm_apply]

theorem scalarUnit (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    QuantumSchur.ScalarUnit (Mat_ (Pairs C)) := by
  let A := 𝟙_ (Mat_ (Pairs C))
  constructor
  · intro z w e
    have h : z • 𝟙 (line (𝟙_ C)) = w • 𝟙 (line (𝟙_ C)) := by
      have h' := congrFun (congrFun (show z • 𝟙 A = w • 𝟙 A from congrArg (End.linearEquiv (R := ℂ)) e) PUnit.unit) PUnit.unit
      change z • (𝟙 A) PUnit.unit PUnit.unit = w • (𝟙 A) PUnit.unit PUnit.unit at h'
      rw [Mat_.id_apply_self] at h'
      exact h'
    exact (lineScalar_id _ z).symm.trans ((congrArg (lineScalar _) h).trans (lineScalar_id _ w))
  intro f
  refine ⟨lineScalar (𝟙_ C) ((End.linearEquiv (R := ℂ) f) PUnit.unit PUnit.unit),?_⟩
  apply (End.linearEquiv (R := ℂ)).injective
  funext i j
  cases i
  cases j
  change lineScalar (𝟙_ C) ((End.linearEquiv (R := ℂ) f) PUnit.unit PUnit.unit) • (𝟙 A) PUnit.unit PUnit.unit = _
  rw [Mat_.id_apply_self]
  exact lineScalar_restore _ _

end CatLib.LongoRehren
