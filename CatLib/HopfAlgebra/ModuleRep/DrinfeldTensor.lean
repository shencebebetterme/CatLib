/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:26:53 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.TensorPairing
public import CatLib.CategoryTheory.Monoidal.Duality.BraidedPairingEvaluation

/-! # The tensor formula for the action of the Drinfeld element

The paired form of the categorical tensor identity applies to the
algebraic duals of arbitrary modules, even in infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
    (X Y : ModuleRep k H)
local notation "Q" => (TensorLeg.flipUnit q.R * q.R)
local notation "A" => tensor X Y
local notation "D" => tensor (antipodeDual Y) (antipodeDual X)
local notation "P" => tensorPairing (dualEvaluation X) (dualEvaluation Y)

theorem doubleBraiding_action (t : X.V ⊗[k] Y.V) :
    letI := braidedCategory q
    (linear (doubleBraiding X Y).hom).hom t = X.tensorAction Y (Q).val t := by
  let := braidedCategory q
  change TensorProduct.comm k Y.V X.V (Y.tensorAction X q.R.val
    (TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val t))) =
      X.tensorAction Y ((TensorLeg.flipUnit q.R).val * q.R.val) t
  rw [swap_action, map_mul, TensorProduct.comm_comm]
  rfl

theorem drinfeld_pair_tensor_action (x : X.V) (y : Y.V) (φ : Module.Dual k X.V) (ψ : Module.Dual k Y.V) :
    FiniteDual.pair φ ψ ((A).ρ q.drinfeldUnit.val (X.tensorAction Y (Q).val (x ⊗ₜ[k] y))) =
      φ (X.ρ q.drinfeldUnit.val x) * ψ (Y.ρ q.drinfeldUnit.val y) := by
  let := braidedCategory q
  let eX := (β_ X (antipodeDual X)).hom ≫ dualEvaluation X
  let eY := (β_ Y (antipodeDual Y)).hom ≫ dualEvaluation Y
  have e := braided_tensorPairing_explicit (dualEvaluation X) (dualEvaluation Y)
  have h := congrArg (fun f => (linear f).hom ((x ⊗ₜ[k] y) ⊗ₜ[k] (ψ ⊗ₜ[k] φ))) e
  change (linear ((β_ (A) (D)).hom ≫ P)).hom
    ((linear (doubleBraiding X Y).hom).hom (x ⊗ₜ[k] y) ⊗ₜ[k] (ψ ⊗ₜ[k] φ)) =
      (linear eX).hom (((show k from (linear eY).hom (y ⊗ₜ[k] ψ)) • x) ⊗ₜ[k] φ) at h
  rw [crossed_tensorPairing, doubleBraiding_action q, ← smul_tmul', map_smul] at h
  change _ = (show k from (linear eY).hom (y ⊗ₜ[k] ψ)) * (show k from (linear eX).hom (x ⊗ₜ[k] φ)) at h
  rw [show (linear eX).hom (x ⊗ₜ[k] φ) = _ from crossed_dualEvaluation q x φ,
      show (linear eY).hom (y ⊗ₜ[k] ψ) = _ from crossed_dualEvaluation q y ψ, mul_comm] at h
  exact h

end CatLib.ModuleRep
