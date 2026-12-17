/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:02:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerGenerators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Bialgebra of the divided-power specialization

Coassociativity is verified at every order, even where the quantum
factorial is zero. Both expansions have coefficient `qᵢ^(-rs-rt-st)`
in the channel of orders `(r,s,t)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
local notation "S" => Specialized D
local notation "Δ" => specializedCoproduct D
local notation "ε" => specializedAugmentation D

private theorem sum_triples {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f g : ℕ × ℕ → ℕ × ℕ → M)
    (h : ∀ r s t, f (r+s,t) (r,s) = g (r,s+t) (s,t)) :
    (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, f x y) =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, g x y := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun x _ => ⟨(x.2.1,x.2.2+x.1.2),(x.2.2,x.1.2)⟩)
    (fun x _ => ⟨(x.1.1+x.2.1,x.2.2),(x.1.1,x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨i,j⟩,⟨r,s⟩⟩ hx
    simp only [mem_sigma, mem_antidiagonal] at hx
    obtain ⟨hn,rfl⟩ := hx
  · exact mem_sigma.mpr ⟨mem_antidiagonal.mpr ((add_assoc _ _ _).symm.trans hn),
      mem_antidiagonal.mpr rfl⟩
  · exact mem_sigma.mpr ⟨mem_antidiagonal.mpr ((add_assoc _ _ _).trans hn),
      mem_antidiagonal.mpr rfl⟩
  · rfl
  · rfl
  · exact h _ _ _

omit [CharZero k] in
private theorem coefficient_assoc (u : kˣ) (r s t : ℕ) :
    weight u (-((r+s : ℕ) : ℤ) * t) * weight u (-(r : ℤ) * s) =
      weight u (-(r : ℤ) * ((s+t : ℕ) : ℤ)) * weight u (-(s : ℤ) * t) := by
  rw [← weight_add, ← weight_add]
  congr 1
  push_cast
  ring

theorem coassociativity :
    (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (.id k S)).comp Δ) =
      (Algebra.TensorProduct.map (.id k S) Δ).comp Δ := by
  apply specialized_hom_ext D
  · intro s i n
    cases s <;>
      simp only [AlgHom.comp_apply, coproduct_pos, coproduct_neg, map_sum, map_smul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_pow, map_mul,
        specializedCoproduct_torus, specializedCoproduct_torusInv, Finset.mul_sum,
        sum_tmul, tmul_sum, Finset.smul_sum] <;>
      apply sum_triples <;> intro r s t <;>
      simp only [Algebra.TensorProduct.tmul_pow, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
        ← smul_tmul', tmul_smul, map_smul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul,
        smul_smul, coefficient_assoc, ← mul_assoc, ← pow_add]
    rw [add_comm t s]
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torus, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rfl
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torusInv, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rfl

theorem counit_left :
    (Algebra.TensorProduct.map ε (.id k S)).comp Δ = (Algebra.TensorProduct.lid k S).symm := by
  apply specialized_hom_ext D
  · intro s i n
    cases s <;> simp only [AlgHom.comp_apply, coproduct_pos, coproduct_neg, map_sum, map_smul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_pow,
      counit_torusInv, one_pow, one_mul, counit_dp] <;>
      rw [sum_eq_single_of_mem (0,n) (by simp)]
    all_goals
      first
      | rintro ⟨a,b⟩ ha hne
        have h : a ≠ 0 := by
          intro e
          subst a
          exact hne (by simp_all)
        simp [h]
      | simp [Algebra.TensorProduct.lid_symm_apply]
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torus, Algebra.TensorProduct.map_tmul,
      counit_torus, AlgHom.id_apply]
    rfl
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torusInv, Algebra.TensorProduct.map_tmul,
      counit_torusInv, AlgHom.id_apply]
    rfl

theorem counit_right :
    (Algebra.TensorProduct.map (.id k S) ε).comp Δ = (Algebra.TensorProduct.rid k k S).symm := by
  apply specialized_hom_ext D
  · intro s i n
    cases s <;> simp only [AlgHom.comp_apply, coproduct_pos, coproduct_neg, map_sum, map_smul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_pow,
      counit_torus, one_pow, one_mul, counit_dp] <;>
      rw [sum_eq_single_of_mem (n,0) (by simp)]
    all_goals
      first
      | rintro ⟨a,b⟩ ha hne
        have h : b ≠ 0 := by
          intro e
          subst b
          exact hne (by simp_all)
        simp [h]
      | simp [Algebra.TensorProduct.rid_symm_apply]
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torus, Algebra.TensorProduct.map_tmul,
      counit_torus, AlgHom.id_apply]
    rfl
  · intro i
    simp only [AlgHom.comp_apply, specializedCoproduct_torusInv, Algebra.TensorProduct.map_tmul,
      counit_torusInv, AlgHom.id_apply]
    rfl

instance bialgebra : Bialgebra k S :=
  Bialgebra.ofAlgHom Δ ε (coassociativity D) (counit_left D) (counit_right D)

end CatLib.QuantumGroup.Lusztig
