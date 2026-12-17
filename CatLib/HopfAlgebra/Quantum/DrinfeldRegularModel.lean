/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:39:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldCoproduct
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Testing the coproduct on a small copy of the regular module

A reconstructed Hopf algebra may live in a larger universe than its
field. A linear model of the regular module suffices in the tensor
identity. Finite-dimensional algebras always admit such a model.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory TensorLeg TensorProduct Module
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "Q" => (flipUnit q.R * q.R)
local notation "U" => q.drinfeldUnit.val
variable {V : Type u} [AddCommGroup V] [Module k V] (e : H ≃ₗ[k] V)

private def regularModel (e : H ≃ₗ[k] V) : ModuleRep k H :=
  ⟨ModuleCat.of k V, (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k H)⟩

private theorem regularModel_action (a b : H) :
    (regularModel e).ρ a (e b) = e (a*b) := by
  change e (a * e.symm (e b)) = _
  rw [e.symm_apply_apply]

private theorem model_tensorAction (s t : H ⊗[k] H) :
    (regularModel e).tensorAction (regularModel e) s (TensorProduct.map e.toLinearMap e.toLinearMap t) =
      TensorProduct.map e.toLinearMap e.toLinearMap (s*t) := by
  induction s with
  | add s w hs hw => simp only [map_add, LinearMap.add_apply, add_mul, hs, hw]
  | tmul a b =>
    induction t with
    | add t w ht hw => simp only [map_add, mul_add, ht, hw]
    | tmul c d =>
      rw [TensorProduct.map_tmul, ModuleRep.tensorAction_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]
      exact congrArg₂ (fun x y : V => x ⊗ₜ[k] y) (regularModel_action e a c) (regularModel_action e b d)

theorem delta_drinfeld_of_regularModel (e : H ≃ₗ[k] V) :
    (Δ) (U) = ((U) ⊗ₜ[k] (U)) * ((Q)⁻¹).val ∧
    (Δ) (U) = ((Q)⁻¹).val * ((U) ⊗ₜ[k] (U)) := by
  have sep (x y : V) (h : ∀ φ : Dual k V, φ x = φ y) : x = y :=
    (Basis.ofVectorSpace k V).eval_injective (LinearMap.ext h)
  have h : TensorProduct.map e.toLinearMap e.toLinearMap ((Δ) (U) * (Q).val) =
      TensorProduct.map e.toLinearMap e.toLinearMap ((U) ⊗ₜ[k] (U)) := by
    apply FiniteDual.tensor_ext id id sep sep
    intro φ ψ
    have a := ModuleRep.drinfeld_pair_tensor_action q (regularModel e) (regularModel e) (e 1) (e 1) φ ψ
    change FiniteDual.pair φ ψ ((regularModel e).tensorAction (regularModel e) ((Δ) (U))
      ((regularModel e).tensorAction (regularModel e) (Q).val (e 1 ⊗ₜ[k] e 1))) = _ at a
    rw [show e 1 ⊗ₜ[k] e 1 = TensorProduct.map e.toLinearMap e.toLinearMap (1 : H ⊗[k] H) from rfl,
      model_tensorAction, mul_one, model_tensorAction, regularModel_action, mul_one] at a
    exact a
  have h' : (Δ) (U) * (Q).val = (U) ⊗ₜ[k] (U) := (TensorProduct.congr e e).injective h
  rw [← h']
  exact ⟨by simp [mul_assoc], by rw [← (q.monodromy_commutes_delta (U)).eq]; simp [← mul_assoc]⟩

theorem delta_drinfeld_of_finiteDimensional [FiniteDimensional k H] :
    (Δ) (U) = ((U) ⊗ₜ[k] (U)) * ((Q)⁻¹).val ∧
    (Δ) (U) = ((Q)⁻¹).val * ((U) ⊗ₜ[k] (U)) :=
  q.delta_drinfeld_of_regularModel (Module.finBasis k H).equivFun

end CatLib.QuasitriangularStructure
