/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:32:28 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DualAction
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Coevaluation

/-!
# Duals of finite-dimensional Hopf algebra representations (EGNO Corollary 5.3.7(i))

EGNO's left dual is Mathlib's right dual, with evaluation on `Xᘁ ⊗ X`.
The two antipode identities make the usual contraction and coevaluation
intertwiners. Only the representation space has to be finite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (X : FiniteModuleRep k A)

/-- Contracting after the two actions multiplies the second algebra element
on the left by the antipode of the first. -/
private theorem contract_action (φ : Module.Dual k X.V) (x : X.V) :
    contractLeft k X.V ∘ₗ TensorProduct.map ((dual X).eval φ) (X.eval x) =
      φ ∘ₗ X.eval x ∘ₗ LinearMap.mul' k A ∘ₗ (antipode k).rTensor A := by
  refine TensorProduct.ext' fun a b => ?_
  change φ (X.ρ (antipode k a) (X.ρ b x)) = φ (X.ρ (antipode k a * b) x)
  rw [map_mul]
  rfl

/-- The ordinary pairing intertwines the action with the counit. -/
theorem dualEvaluation_comm (a : A) (t : Module.Dual k X.V ⊗[k] X.V) :
    contractLeft k X.V ((tensor (dual X) X).ρ a t) =
      (unit k A).ρ a (contractLeft k X.V t) := by
  suffices h : contractLeft k X.V ∘ₗ (tensor (dual X) X).ρ a =
      (unit k A).ρ a ∘ₗ contractLeft k X.V from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun (φ : Module.Dual k X.V) x => ?_
  have h := LinearMap.congr_fun (contract_action X φ x) (Coalgebra.comul (R := k) a)
  change contractLeft k X.V (TensorProduct.map ((dual X).eval φ) (X.eval x) _) =
    φ (X.ρ (LinearMap.mul' k A ((antipode k).rTensor A (Coalgebra.comul a))) x) at h
  rw [mul_antipode_rTensor_comul_apply, X.ρ.commutes] at h
  exact (congrArg (contractLeft k X.V) (tensor_ρ_apply_tmul (dual X) X a φ x)).trans
    (h.trans (map_smul φ (Coalgebra.counit (R := k) a) x))

/-- The canonical identification of `X ⊗ X*` with endomorphisms of the vector space. -/
private def tensorEndEquiv : X.V ⊗[k] Module.Dual k X.V ≃ₗ[k] Module.End k X.V :=
  (TensorProduct.comm k _ _).trans (dualTensorHomEquiv k X.V X.V)

/-- Under the endomorphism identification, acting on the coevaluation tensor
multiplies the first algebra element by the antipode of the second. -/
private theorem coeval_action (z : A ⊗[k] A) :
    tensorEndEquiv X (X.tensorAction (dual X) z (coevaluation k X.V 1)) =
      X.ρ (LinearMap.mul' k A ((antipode k).lTensor A z)) := by
  let c := coevaluation k X.V 1
  let act : A ⊗[k] A →ₗ[k] Module.End k (X.V ⊗[k] Module.Dual k X.V) :=
    (X.tensorAction (dual X)).toLinearMap
  suffices h : (tensorEndEquiv X).toLinearMap ∘ₗ LinearMap.applyₗ (R := k) c ∘ₗ act =
      X.ρ.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ (antipode k).lTensor A from
    LinearMap.congr_fun h z
  refine TensorProduct.ext' fun a b => ?_
  have hab : act (a ⊗ₜ[k] b) = TensorProduct.map (X.ρ a) (X.ρ (antipode k b)).dualMap :=
    tensorAction_tmul X (dual X) a b
  change tensorEndEquiv X (act (a ⊗ₜ[k] b) (coevaluation k X.V 1)) =
    X.ρ (a * antipode k b)
  rw [hab, map_mul]
  apply LinearMap.ext
  intro x
  rw [coevaluation_apply_one, map_sum, map_sum, LinearMap.sum_apply]
  let B := Module.Basis.ofVectorSpace k X.V
  have h := congrArg (X.ρ a) (B.sum_repr (X.ρ (antipode k b) x))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

/-- The coevaluation tensor is invariant under the diagonal action. -/
theorem dualCoevaluation_comm (a : A) (r : k) :
    coevaluation k X.V ((unit k A).ρ a r) =
      (tensor X (dual X)).ρ a (coevaluation k X.V r) := by
  suffices h : coevaluation k X.V ∘ₗ (unit k A).ρ a =
      (tensor X (dual X)).ρ a ∘ₗ coevaluation k X.V from LinearMap.congr_fun h r
  apply LinearMap.ext_ring
  apply (tensorEndEquiv X).injective
  have h1 : tensorEndEquiv X (coevaluation k X.V 1) = 1 := by
    apply LinearMap.ext
    intro x
    rw [coevaluation_apply_one, map_sum, LinearMap.sum_apply]
    exact (Module.Basis.ofVectorSpace k X.V).sum_repr x
  change tensorEndEquiv X (coevaluation k X.V (Coalgebra.counit (R := k) a * 1)) =
    tensorEndEquiv X (X.tensorAction (dual X) (Coalgebra.comul (R := k) a)
      (coevaluation k X.V 1))
  rw [coeval_action, mul_antipode_lTensor_comul_apply, X.ρ.commutes, ← smul_eq_mul,
    map_smul, map_smul, h1, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of a functional on a vector, as an intertwiner. -/
def dualEvaluation : dual X ⊗ X ⟶ 𝟙_ (FiniteModuleRep k A) :=
  ⟨ModuleCat.ofHom (contractLeft k X.V), dualEvaluation_comm X⟩

/-- The ordinary coevaluation of a finite-dimensional vector space, as an intertwiner. -/
def dualCoevaluation : 𝟙_ (FiniteModuleRep k A) ⟶ X ⊗ dual X :=
  ⟨ModuleCat.ofHom (coevaluation k X.V), dualCoevaluation_comm X⟩

@[simp] theorem dualEvaluation_apply (φ : Module.Dual k X.V) (x : X.V) :
    (dualEvaluation X).hom.hom (φ ⊗ₜ[k] x) = φ x := rfl

@[simp] theorem dualCoevaluation_apply (r : k) :
    (dualCoevaluation X).hom.hom r = coevaluation k X.V r := rfl

/-- The triangle equations are those of the underlying vector spaces. -/
instance exactPairing : ExactPairing X (dual X) where
  coevaluation' := dualCoevaluation X
  evaluation' := dualEvaluation X
  coevaluation_evaluation' := hom_ext (ModuleCat.hom_ext (contractLeft_assoc_coevaluation k X.V))
  evaluation_coevaluation' := hom_ext (ModuleCat.hom_ext (contractLeft_assoc_coevaluation' k X.V))

/-- EGNO Corollary 5.3.7(i). An antipode suffices for EGNO left duals.
No inverse antipode or finite-dimensionality of the algebra is assumed. -/
instance rightRigidCategory : RightRigidCategory (FiniteModuleRep k A) where
  rightDual Y := ⟨dual Y⟩

end CatLib.FiniteModuleRep
