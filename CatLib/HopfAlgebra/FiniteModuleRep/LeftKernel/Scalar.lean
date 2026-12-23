/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:54:45 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coinvariants
public import CatLib.HopfAlgebra.HigherIndicators.Index

/-! # Scalar action from triviality on the dual tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.leftKernel
open CategoryTheory Coalgebra MonoidalCategory LeftCoideal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Project the identity tensor onto any nonzero coordinate. Acting on
the first leg of the triple tensor product then determines a scalar. -/
theorem scalar {X : FiniteModuleRep k H} {a : H} (h : a ∈ leftKernel (dual X ⊗ X)) :
    ∃ z : k, X.ρ a = z • 1 := by
  rcases subsingleton_or_nontrivial X.V with s | n
  · exact ⟨0,LinearMap.ext fun x => Subsingleton.elim _ _⟩
  let t := coevaluation k X.V 1
  have nz : t ≠ 0 := by
    intro z
    obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
    have e := DFunLike.congr_fun (contractLeft_assoc_coevaluation' k X.V) ((1 : k) ⊗ₜ[k] x)
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,
      TensorProduct.lid_tmul,one_smul,show coevaluation k X.V 1 = 0 from z,
      TensorProduct.zero_tmul,map_zero] at e
    exact hx ((TensorProduct.rid k X.V).symm.injective (by rw [map_zero];exact e.symm))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k nz
  let T := TensorProduct.map (X.ρ a) (LinearMap.id (R := k) (M := Module.Dual k X.V))
  refine ⟨f (T t), LinearMap.ext fun x => ?_⟩
  have w (u : X.V ⊗[k] Module.Dual k X.V) :
      (tensor (tensor X (dual X)) X).ρ a (u ⊗ₜ[k] x) = T u ⊗ₜ[k] x := by
    induction u with
    | add u v iu iv => simp only [TensorProduct.add_tmul,map_add,iu,iv]
    | tmul y φ =>
      apply (TensorProduct.assoc k X.V (Module.Dual k X.V) X.V).injective
      erw [associator_comm X (dual X) X, TensorProduct.assoc_tmul,h]
      rfl
  have g := ((dualCoevaluation X) ▷ X).comm a ((1 : k) ⊗ₜ[k] x)
  have r : (tensor (FiniteModuleRep.unit k H) X).ρ a ((1 : k) ⊗ₜ[k] x) =
      (1 : k) ⊗ₜ[k] (X.ρ a x) := by
    apply (TensorProduct.lid k X.V).injective
    rw [leftUnitor_comm,TensorProduct.lid_tmul,TensorProduct.lid_tmul,one_smul,one_smul]
  change TensorProduct.map (coevaluation k X.V) LinearMap.id
      ((tensor (FiniteModuleRep.unit k H) X).ρ a ((1 : k) ⊗ₜ[k] x)) =
    (tensor (tensor X (dual X)) X).ρ a (t ⊗ₜ[k] x) at g
  rw [r,TensorProduct.map_tmul,w] at g
  have e := congrArg (slice f) g
  rw [slice_tmul,slice_tmul,hf,one_smul] at e
  exact e

end

end CatLib.FiniteModuleRep.leftKernel
