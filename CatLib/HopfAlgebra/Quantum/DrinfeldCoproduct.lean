/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:30:14 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.DrinfeldTensor

/-! # The coproduct of the Drinfeld element

Testing the tensor identity on the regular module at 1 ⊗ 1 determines
the coproduct. Decomposable pairs of functionals separate algebraic
tensors even when the two vector spaces are infinite-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory TensorLeg TensorProduct HopfAlgebra
set_option backward.isDefEq.respectTransparency false
universe u v
section
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "Q" => (flipUnit q.R * q.R)

/-- The double crossing commutes with every diagonal action. -/
theorem monodromy_commutes_delta (x : H) : Commute (Q).val ((Δ) x) := by
  have e := congrArg (σ) (q.R_mul_delta x)
  rw [map_mul, map_mul, show (σ) ((σ) ((Δ) x)) = (Δ) x from (σ).symm_apply_apply _] at e
  change (flipUnit q.R).val * (σ) ((Δ) x) = (Δ) x * (flipUnit q.R).val at e
  change (flipUnit q.R).val * q.R.val * (Δ) x = (Δ) x * ((flipUnit q.R).val * q.R.val)
  rw [mul_assoc, q.R_mul_delta, ← mul_assoc, ← mul_assoc, e]

end
section
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "Q" => (flipUnit q.R * q.R)
local notation "U" => q.drinfeldUnit.val

private def regular : ModuleRep k H := ⟨ModuleCat.of k H, Algebra.lmul k H⟩

private theorem regular_tensorAction (z t : H ⊗[k] H) :
    (regular (k := k) (H := H)).tensorAction regular z t = z * t := by
  induction z with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul a b =>
    induction t with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl

theorem delta_drinfeld_mul_monodromy : (Δ) (U) * (Q).val = (U) ⊗ₜ[k] (U) := by
  have sep (x y : H) (e : ∀ φ : Module.Dual k H, φ x = φ y) : x = y :=
    (Module.Basis.ofVectorSpace k H).eval_injective (LinearMap.ext e)
  apply FiniteDual.tensor_ext id id sep sep
  intro φ ψ
  have h := ModuleRep.drinfeld_pair_tensor_action q regular regular (1 : H) (1 : H) φ ψ
  change FiniteDual.pair φ ψ ((regular.tensorAction regular ((Δ) (U)))
      (regular.tensorAction regular (Q).val ((1 : H) ⊗ₜ[k] (1 : H)))) = φ ((U) * 1) * ψ ((U) * 1) at h
  rw [regular_tensorAction, regular_tensorAction] at h
  change FiniteDual.pair φ ψ ((Δ) (U) * ((Q).val * (1 : H ⊗[k] H))) = φ ((U) * 1) * ψ ((U) * 1) at h
  simp only [mul_one] at h
  exact h

/-- Both orders in EGNO 8.9.5(v). -/
theorem delta_drinfeld :
    (Δ) (U) = ((U) ⊗ₜ[k] (U)) * ((Q)⁻¹).val ∧
    (Δ) (U) = ((Q)⁻¹).val * ((U) ⊗ₜ[k] (U)) := by
  rw [← q.delta_drinfeld_mul_monodromy]
  constructor
  · simp [mul_assoc]
  · rw [← (q.monodromy_commutes_delta (U)).eq]
    simp [← mul_assoc]

end
end CatLib.QuasitriangularStructure
