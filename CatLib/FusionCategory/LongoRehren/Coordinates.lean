/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:46:20 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.LineScalar
public import CatLib.CategoryTheory.Linear.DiagonalMatrix
public import CatLib.TensorCategory.Condensation.SchurCoordinates

/-! # The simple classes are the atoms of the diagonal algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory AdditiveEnvelope QuantumSchur
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] cstar
variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R

theorem off_diagonal {i j : I} (n : i ≠ j) (f : (A).X i ⟶ (A).X j) : f = 0 := by
  induction f using LinearTensorProduct.hom_induction with
  | add f g h k => rw [h,k,add_zero]
  | tmul f g =>
    change (f : (R i).rep ⟶ (R j).rep) ⊗ₜ[ℂ] g = 0
    rw [disjoint (R.injective.ne n) f,TensorProduct.zero_tmul]

def coordinates : Coordinates I (diagonal R) where
  eval := {
    toLinearMap := diag A
    invFun := fun f i => lineScalar (R i).rep (f i i)
    left_inv := by
      intro f
      funext i
      change lineScalar (R i).rep (diag A f i i) = f i
      rw [diag_self]
      exact lineScalar_id _ _
    right_inv := by
      intro f
      funext i j
      by_cases h : i = j
      · subst j
        exact (diag_self A (fun l => lineScalar (R l).rep (f l l)) i).trans
          (lineScalar_restore (R i).rep (f i i))
      exact (off_diagonal R h _).trans (off_diagonal R h _).symm }
  mul := diag_mul A
  map_star := diag_dagger A

theorem coordinates_eval (f : I → ℂ) : (coordinates R).eval f = diag A f := rfl

theorem value (f : A ⟶ A) (i : I) :
    (coordinates R).eval.symm f i = lineScalar (R i).rep (f i i) := rfl

end CatLib.LongoRehren
