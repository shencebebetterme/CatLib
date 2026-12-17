/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:58:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Presentation

/-! # The two algebra homomorphisms of EGNO 5.6.2

Exercise 5.6.3 asks for the verification on the defining relations.
In the commutator, the mixed terms cancel by the opposite weights of E and F.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator
variable {k : Type*} [Field k] (q : kˣ)
local notation "U" => QuantumSL2 q
local notation "e" => gen q E
local notation "f" => gen q F
local notation "t" => gen q K
local notation "s" => gen q Kinv
local notation "d" => ((q : k) - (q : k)⁻¹)⁻¹
open TensorProduct
open scoped TensorProduct

/-- The prescribed values of Δ. -/
def delta : QuantumSL2Generator → U ⊗[k] U
  | E => e ⊗ₜ[k] t + 1 ⊗ₜ[k] e
  | F => f ⊗ₜ[k] 1 + s ⊗ₜ[k] f
  | K => t ⊗ₜ[k] t
  | Kinv => s ⊗ₜ[k] s

theorem mixed_terms : (e * s) ⊗ₜ[k] (t * f) = (s * e) ⊗ₜ[k] (f * t) := by
  rw [E_mul_Kinv, K_mul_F, smul_tmul_smul, ← mul_pow, mul_inv_cancel₀ (Units.ne_zero q),
    one_pow, one_smul]

theorem delta_commutator :
    delta q E * delta q F - delta q F * delta q E = d • (delta q K - delta q Kinv) := by
  calc
    _ = (e * f - f * e) ⊗ₜ[k] t + s ⊗ₜ[k] (e * f - f * e) := by
      simp only [delta, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mixed_terms, sub_tmul, tmul_sub]
      abel
    _ = _ := by
      rw [commutator, tmul_smul, ← smul_tmul', ← smul_add, sub_tmul, tmul_sub]
      simp only [delta, sub_add_sub_cancel]

theorem delta_relations : Relations q (delta q) where
  inv_right := by simp [delta, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_left := by simp [delta, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  conjugate_E := by
    have h : t * t * s = t := by rw [mul_assoc, K_mul_Kinv, mul_one]
    simp only [delta, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      conjugate_E, h, mul_one, K_mul_Kinv, tmul_smul, smul_add]
    rfl
  conjugate_F := by
    simp only [delta, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      conjugate_F, mul_one, K_mul_Kinv, one_mul, tmul_smul, smul_add]
    rfl
  commutator := delta_commutator q

/-- The coproduct on the presented algebra. -/
def coproduct : U →ₐ[k] U ⊗[k] U := lift q (delta q) (delta_relations q)

@[simp] theorem coproduct_gen (i : QuantumSL2Generator) :
    coproduct q (gen q i) = delta q i := lift_gen _ _ _ _

/-- The prescribed values of ε. -/
def epsilon : QuantumSL2Generator → k
  | E | F => 0
  | K | Kinv => 1

theorem epsilon_relations : Relations q (epsilon (k := k)) := by
  constructor <;> simp [epsilon]

/-- The counit on the presented algebra. -/
def augmentation : U →ₐ[k] k := lift q epsilon (epsilon_relations q)

@[simp] theorem augmentation_gen (i : QuantumSL2Generator) :
    augmentation q (gen q i) = epsilon i := lift_gen _ _ _ _

end CatLib.QuantumSL2
