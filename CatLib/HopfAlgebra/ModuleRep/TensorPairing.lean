/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:49 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.AntipodeDual
public import CatLib.CategoryTheory.Monoidal.Duality.BraidedTensorPairing

/-! # The tensor pairing on dual modules -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TwistedBy FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable (X Y : ModuleRep k H)
local notation "S" => antipode k (A := H)
local notation "A" => tensor X Y
local notation "D" => tensor (antipodeDual Y) (antipodeDual X)
local notation "P" => tensorPairing (dualEvaluation X) (dualEvaluation Y)

theorem tensorPairing_pure (x : X.V) (y : Y.V) (φ : Module.Dual k X.V) (ψ : Module.Dual k Y.V) :
    (linear P).hom ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] (x ⊗ₜ[k] y)) = φ x * ψ y := by
  change ψ (φ x • y) = _
  exact map_smul ψ (φ x) y

theorem tensorPairing_functional (φ : Module.Dual k X.V) (ψ : Module.Dual k Y.V)
    (t : X.V ⊗[k] Y.V) :
    (linear P).hom ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] t) = FiniteDual.pair φ ψ t := by
  induction t with
  | tmul x y => exact tensorPairing_pure X Y x y φ ψ
  | add t w ht hw => simp only [tmul_add, map_add, ht, hw]

theorem tensorPairing_move (b : H) (φ : Module.Dual k X.V) (ψ : Module.Dual k Y.V)
    (t : X.V ⊗[k] Y.V) :
    (linear P).hom (((D).ρ b (ψ ⊗ₜ[k] φ)) ⊗ₜ[k] t) =
      (linear P).hom ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] ((A).ρ ((S) b) t)) := by
  induction t with
  | add t w ht hw => simp only [tmul_add, map_add, ht, hw]
  | tmul x y =>
    rw [tensor_ρ_apply_tmul, tensor_ρ_apply_tmul]
    have e := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := H)) b
    change Coalgebra.comul ((S) b) = TensorProduct.map (S) (S)
      (TensorProduct.comm k H H (Coalgebra.comul b)) at e
    rw [e]
    generalize Coalgebra.comul (R := k) b = v
    induction v with
    | tmul a c =>
      simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul]
      rw [tensorPairing_functional, FiniteDual.pair_tmul]
      exact (tensorPairing_pure X Y (X.ρ ((S) c) x) (Y.ρ ((S) a) y) φ ψ).symm
    | add v w hv hw => simp only [map_add, add_tmul, tmul_add, hv, hw]

variable (q : QuasitriangularStructure k H)

/-- Crossing the two pairs and then evaluating amounts to acting by u on X ⊗ Y. -/
theorem crossed_tensorPairing (φ : Module.Dual k X.V) (ψ : Module.Dual k Y.V)
    (t : X.V ⊗[k] Y.V) :
    letI := braidedCategory q
    (linear ((β_ (A) (D)).hom ≫ P)).hom (t ⊗ₜ[k] (ψ ⊗ₜ[k] φ)) =
      FiniteDual.pair φ ψ ((A).ρ q.drinfeldUnit.val t) := by
  let := braidedCategory q
  change (linear P).hom (TensorProduct.comm k (A).V (D).V
    ((A).tensorAction (D) q.R.val (t ⊗ₜ[k] (ψ ⊗ₜ[k] φ)))) =
    FiniteDual.pair φ ψ ((A).ρ (leftAction 1 (Algebra.TensorProduct.comm k H H q.R.val)) t)
  rw [tensorAction_apply_tmul]
  generalize q.R.val = z
  induction z with
  | tmul a b =>
    change (linear P).hom (((D).ρ b (ψ ⊗ₜ[k] φ)) ⊗ₜ[k] ((A).ρ a t)) =
      FiniteDual.pair φ ψ ((A).ρ ((S) b * 1 * a) t)
    rw [tensorPairing_move, tensorPairing_functional, mul_one, map_mul]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end CatLib.ModuleRep
