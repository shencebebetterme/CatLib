/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:51:45 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DualEvaluation
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Pivotal.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Ordinary traces of the two categorical traces of a module

The underlying bidual is the algebraic bidual. Evaluating a quantum
trace on the unit vector gives the ordinary trace after the canonical
identification with that bidual.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Module TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "C" => FiniteModuleRep k H

def bidualMap {X : C} (f : X ⟶ (doubleDual C).obj X) : Module.End k X.V :=
  (Module.evalEquiv k X.V).symm.toLinearMap ∘ₗ f.hom.hom

def bidualAutomorphism {X : C} (e : X ≅ (doubleDual C).obj X) : X.V ≃ₗ[k] X.V :=
  ((forget k H).mapIso e).toLinearEquiv.trans (Module.evalEquiv k X.V).symm

theorem trace_bidualMap {X : C} (f : X ⟶ (doubleDual C).obj X) :
    (leftQuantumTrace f).asHom.hom.hom (1 : k) = LinearMap.trace k X.V (bidualMap f) := by
  classical
  let b := Basis.ofVectorSpace k X.V
  change _root_.contractLeft k (Dual k X.V) (TensorProduct.map f.hom.hom (LinearMap.id : Dual k X.V →ₗ[k] Dual k X.V)
    (coevaluation k X.V 1)) = _
  rw [coevaluation_apply_one, map_sum, map_sum, LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (show Dual k (Dual k X.V) from f.hom.hom (b i)) (b.coord i) = b.repr (bidualMap f (b i)) i
  exact (DFunLike.congr_fun ((Module.evalEquiv k X.V).apply_symm_apply (f.hom.hom (b i))) (b.coord i)).symm

theorem bidualMap_mate_inverse {X : C} (e : X ≅ (doubleDual C).obj X) :
    bidualMap (rightAdjointMate e.inv) = (bidualAutomorphism e).symm.toLinearMap.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  have h := rightAdjointMate_apply e.inv φ (Module.evalEquiv k X.V x)
  have v := (Module.evalEquiv k (Dual k X.V)).apply_symm_apply
    (show Dual k (Dual k (Dual k X.V)) from (rightAdjointMate e.inv).hom.hom φ)
  exact (DFunLike.congr_fun v (Module.evalEquiv k X.V x)).trans h

/-- The module structure on the double dual is the action through S². -/
theorem bidualAutomorphism_comm {X : C} (e : X ≅ (doubleDual C).obj X) (a : H) (x : X.V) :
    bidualAutomorphism e (X.ρ a x) = X.ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k a))
      (bidualAutomorphism e x) := by
  apply (Module.evalEquiv k X.V).injective
  apply LinearMap.ext
  intro φ
  have h := congrArg (fun b : Dual k (Dual k X.V) => b φ) (e.hom.comm a x)
  have v (y : X.V) := (Module.evalEquiv k X.V).apply_symm_apply (e.hom.hom y)
  exact (DFunLike.congr_fun (v _) φ).trans (h.trans
    (DFunLike.congr_fun (v x) ((X.ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k a))).dualMap φ)).symm)

end CatLib.FiniteModuleRep
