/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:24:23 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Projection identities for the tensor product of bialgebras -/

@[expose] public section
noncomputable section
namespace CatLib.Hopf
open TensorProduct Coalgebra
universe u
variable (k A B : Type u) [Field k] [Ring A] [Ring B] [Bialgebra k A] [Bialgebra k B]

/-- Apply the counit to the second tensor factor. -/
def tensorFst : A ⊗[k] B →ₐc[k] A :=
  (Bialgebra.TensorProduct.rid k k A).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id k A) (Bialgebra.counitBialgHom k B))

/-- Apply the counit to the first tensor factor. -/
def tensorSnd : A ⊗[k] B →ₐc[k] B :=
  (Bialgebra.TensorProduct.lid k B).toBialgHom.comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k A) (BialgHom.id k B))

@[simp] theorem tensorFst_tmul (a : A) (b : B) :
    tensorFst k A B (a ⊗ₜ[k] b) = counit (R := k) b • a := rfl

@[simp] theorem tensorSnd_tmul (a : A) (b : B) :
    tensorSnd k A B (a ⊗ₜ[k] b) = counit (R := k) a • b := rfl

theorem projections_comul (x : A ⊗[k] B) :
    TensorProduct.map (tensorFst k A B).toAlgHom.toLinearMap
      (tensorSnd k A B).toAlgHom.toLinearMap (comul (R:=k) x) = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add,a,b]
  | tmul x y =>
    convert congr(TensorProduct.rid k _ $(lTensor_counit_comul (R := k) x) ⊗ₜ[k]
      TensorProduct.lid k _ $(rTensor_counit_comul (R := k) y))
    · dsimp
      hopf_tensor_induction comul (R := k) x with x₁ x₂
      hopf_tensor_induction comul (R := k) y with y₁ y₂
      dsimp
      rw [tmul_smul, tmul_smul, smul_tmul', smul_tmul', smul_comm]
    all_goals simp

theorem projections_comul_swap (x : A ⊗[k] B) :
    TensorProduct.map (tensorSnd k A B).toAlgHom.toLinearMap
      (tensorFst k A B).toAlgHom.toLinearMap (comul (R:=k) x) = TensorProduct.comm k A B x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add,a,b]
  | tmul x y =>
    convert congr(TensorProduct.rid k _ $(lTensor_counit_comul (R := k) y) ⊗ₜ[k]
      TensorProduct.lid k _ $(rTensor_counit_comul (R := k) x))
    · dsimp
      hopf_tensor_induction comul (R := k) x with x₁ x₂
      hopf_tensor_induction comul (R := k) y with y₁ y₂
      dsimp
      rw [tmul_smul, tmul_smul, smul_tmul', smul_tmul', smul_comm]
    all_goals simp

end CatLib.Hopf
