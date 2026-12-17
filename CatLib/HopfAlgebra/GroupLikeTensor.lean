/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:35:54 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-! # Grouplike elements of a tensor product of coalgebras

Applying one counit gives each factor. Applying the two projections to
the coproduct reconstructs the original tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupLikeTensor
open Coalgebra TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

def first : A ⊗[k] B →ₗc[k] A := (Coalgebra.TensorProduct.rid k k A).toCoalgHom.comp
  ((counitCoalgHom k B).lTensor A)

def second : A ⊗[k] B →ₗc[k] B := (Coalgebra.TensorProduct.lid k B).toCoalgHom.comp
  ((counitCoalgHom k A).rTensor B)

private theorem project_four (s : A ⊗[k] A) (t : B ⊗[k] B) :
    TensorProduct.map first.toLinearMap second.toLinearMap
      (AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B (s ⊗ₜ[k] t)) =
    TensorProduct.rid k A ((counit (R := k)).lTensor A s) ⊗ₜ[k]
      TensorProduct.lid k B ((counit (R := k)).rTensor B t) := by
  induction s with
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  | tmul a b =>
    induction t with
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul c d =>
      change (counit (R := k) c • a) ⊗ₜ[k] (counit (R := k) b • d) =
        (counit (R := k) b • a) ⊗ₜ[k] (counit (R := k) c • d)
      simp only [smul_tmul_smul, mul_comm]

theorem project_comul (x : A ⊗[k] B) :
    TensorProduct.map first.toLinearMap second.toLinearMap (comul x) = x := by
  induction x with
  | tmul a b =>
    rw [TensorProduct.comul_tmul, project_four, lTensor_counit_comul, rTensor_counit_comul]
    simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem eq_tmul {x : A ⊗[k] B} (h : IsGroupLikeElem k x) : x = first x ⊗ₜ[k] second x := by
  have e := project_comul x
  rw [h.comul_eq_tmul_self, TensorProduct.map_tmul] at e
  exact e.symm

theorem factors {x : A ⊗[k] B} (h : IsGroupLikeElem k x) :
    ∃ a : GroupLike k A, ∃ b : GroupLike k B, x = a.val ⊗ₜ[k] b.val :=
  ⟨⟨_,h.map first⟩, ⟨_,h.map second⟩, eq_tmul h⟩

end CatLib.GroupLikeTensor
