/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:09:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Antipode

/-! # Bijectivity and uniqueness in EGNO 5.6.2

Squaring S gives conjugation by K. Uniqueness concerns the three maps
on the fixed presented algebra. No extra prescription on K⁻¹ is needed.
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

open HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

theorem antipode_sq (a : U) : antipode k (antipode k a) = t * a * s := by
  induction ((adjoin_range_gen q).ge ⟨⟩ : a ∈ Algebra.adjoin k (Set.range (gen q)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    cases i <;> simp only [antipode_gen, antipodeValue, map_neg, antipode_mul_antidistrib]
    · rw [mul_neg t (e * s), neg_neg, mul_assoc]
    · rw [neg_mul (t * f) s, neg_neg]
    · rw [mul_assoc, K_mul_Kinv, mul_one]
    · rw [K_mul_Kinv, one_mul]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, antipode_one,
      antipode_one, mul_smul_comm, smul_mul_assoc, mul_one, K_mul_Kinv]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
  | mul a b _ _ ha hb =>
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, ha, hb]
    simp only [mul_assoc, ← mul_assoc s t, Kinv_mul_K, one_mul]

theorem hasBijectiveAntipode : HasBijectiveAntipode k U := by
  constructor
  · intro a b h
    have hab := congrArg (antipode k) h
    rw [antipode_sq, antipode_sq] at hab
    have cancel (x : U) : s * (t * x * s) * t = x := by
      rw [← mul_assoc, ← mul_assoc, Kinv_mul_K, one_mul, mul_assoc, Kinv_mul_K, mul_one]
    exact (cancel a).symm.trans ((congrArg (fun x => s * x * t) hab).trans (cancel b))
  · intro a
    refine ⟨antipode k (s * a * t), ?_⟩
    rw [antipode_sq, ← mul_assoc, ← mul_assoc, K_mul_Kinv, one_mul, mul_assoc,
      K_mul_Kinv, mul_one]

/-- Algebra maps are determined by the values given in the book. -/
theorem hom_ext_EFK {B : Type*} [Semiring B] [Algebra k B] {a b : U →ₐ[k] B}
    (hE : a e = b e) (hF : a f = b f) (hK : a t = b t) : a = b := by
  apply hom_ext q
  rintro (_ | _ | _ | _)
  · exact hE
  · exact hF
  · exact hK
  · exact left_inv_eq_right_inv (a := b t) (by rw [← hK, ← map_mul, Kinv_mul_K, map_one])
      (by rw [← map_mul, K_mul_Kinv, map_one])

/-- Uniqueness of the structure maps Δ, ε and S in Theorem 5.6.2. -/
theorem unique (Δ : U →ₐ[k] U ⊗[k] U) (ε : U →ₐ[k] k) (S : U →ₐ[k] Uᵐᵒᵖ)
    (hΔE : Δ e = delta q E) (hΔF : Δ f = delta q F) (hΔK : Δ t = delta q K)
    (hεE : ε e = 0) (hεF : ε f = 0) (hεK : ε t = 1)
    (hSE : S e = MulOpposite.op (-(e * s))) (hSF : S f = MulOpposite.op (-(t * f)))
    (hSK : S t = MulOpposite.op s) :
    Δ = coproduct q ∧ ε = augmentation q ∧ S = antiHom q := by
  refine ⟨hom_ext_EFK q ?_ ?_ ?_, hom_ext_EFK q ?_ ?_ ?_, hom_ext_EFK q ?_ ?_ ?_⟩
  all_goals simp only [coproduct_gen, augmentation_gen, antiHom_gen, antipodeValue, epsilon,
    hΔE, hΔF, hΔK, hεE, hεF, hεK, hSE, hSF, hSK]

end CatLib.QuantumSL2
