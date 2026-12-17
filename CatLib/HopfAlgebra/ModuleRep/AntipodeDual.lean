/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:24:27 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Braided
public import CatLib.HopfAlgebra.Quantum.DrinfeldUnit
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import Mathlib.LinearAlgebra.Coevaluation

/-! # Invariant evaluation on an arbitrary module and its algebraic dual

Evaluation is an intertwiner even when the module has no coevaluation.
This is sufficient for the pairing proof of Drinfeld's tensor formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TwistedBy
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (X : ModuleRep k H)
local notation "S" => antipode k (A := H)

/-- The contragredient action on the full linear dual. -/
def antipodeDual : ModuleRep k H where
  V := ModuleCat.of k (Module.Dual k X.V)
  ρ := AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ X.ρ.toLinearMap ∘ₗ (S))
    (by change (X.ρ ((S) 1)).dualMap = _; rw [antipode_one, map_one]; rfl)
    (fun a b => by
      change (X.ρ ((S) (a * b))).dualMap = _
      rw [antipode_mul_antidistrib, map_mul]
      rfl)

/-- Evaluation commutes with the diagonal H-action without a dimension bound. -/
def dualEvaluation : antipodeDual X ⊗ X ⟶ 𝟙_ (ModuleRep k H) := by
  refine homMk (ModuleCat.ofHom (contractLeft k X.V)) fun a => ?_
  suffices e : contractLeft k X.V ∘ₗ (tensor (antipodeDual X) X).ρ a =
      (unit k H).ρ a ∘ₗ contractLeft k X.V from LinearMap.congr_fun e
  refine TensorProduct.ext' fun (φ : Module.Dual k X.V) x => ?_
  have h : contractLeft k X.V ∘ₗ TensorProduct.map ((antipodeDual X).eval φ) (X.eval x) =
      φ ∘ₗ X.eval x ∘ₗ LinearMap.mul' k H ∘ₗ (S).rTensor H := by
    refine TensorProduct.ext' fun b c => ?_
    change φ (X.ρ ((S) b) (X.ρ c x)) = φ (X.ρ ((S) b * c) x)
    rw [map_mul]
    rfl
  have v := LinearMap.congr_fun h (Coalgebra.comul (R := k) a)
  change contractLeft k X.V (TensorProduct.map ((antipodeDual X).eval φ) (X.eval x) _) =
    φ (X.ρ (LinearMap.mul' k H ((S).rTensor H (Coalgebra.comul a))) x) at v
  rw [mul_antipode_rTensor_comul_apply, X.ρ.commutes] at v
  exact (congrArg (contractLeft k X.V) (tensor_ρ_apply_tmul (antipodeDual X) X a φ x)).trans
    (v.trans (map_smul φ (Coalgebra.counit (R := k) a) x))

variable {X} (q : QuasitriangularStructure k H)

/-- Evaluation after crossing a vector past its functional. -/
theorem crossed_dualEvaluation (x : X.V) (φ : Module.Dual k X.V) :
    letI := braidedCategory q
    (linear ((β_ X (antipodeDual X)).hom ≫ dualEvaluation X)).hom (x ⊗ₜ[k] φ) =
      φ (X.ρ q.drinfeldUnit.val x) := by
  let := braidedCategory q
  change contractLeft k X.V (TensorProduct.comm k X.V (Module.Dual k X.V)
    (X.tensorAction (antipodeDual X) q.R.val (x ⊗ₜ[k] φ))) =
    φ (X.ρ (leftAction 1 (Algebra.TensorProduct.comm k H H q.R.val)) x)
  rw [tensorAction_apply_tmul]
  generalize q.R.val = t
  induction t with
  | tmul a b =>
    change φ (X.ρ ((S) b) (X.ρ a x)) = φ (X.ρ ((S) b * 1 * a) x)
    rw [mul_one, map_mul]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end CatLib.ModuleRep
