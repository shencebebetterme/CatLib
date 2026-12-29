/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:04:39 +08:00
-/
module

public import CatLib.Modular.Transitive.Even
public import CatLib.NumberTheory.PrimitiveAutomorphism
public import CatLib.NumberTheory.ReciprocalPair

/-! # Cyclotomic normalization for the even SU(2) labels -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar SlTwo Polynomial
open scoped Classical
set_option maxHeartbeats 1150000
variable {k p : ℕ}
set_option backward.isDefEq.respectTransparency false

def phase (k : ℕ) : ℂ := Complex.exp (-Real.pi * Complex.I / (k+2:ℂ))

theorem phase_primitive (k : ℕ) : IsPrimitiveRoot (phase k ^ 2) (k+2) := by
  have b : phase k ^ 2 = (Complex.exp (2*Real.pi*Complex.I/(k+2:ℕ)))⁻¹ := by
    rw [phase,← Complex.exp_nat_mul,← Complex.exp_neg]
    push_cast
    congr 1
    ring
  rw [b]
  exact (Complex.isPrimitiveRoot_exp _ (by omega)).inv

theorem phase_conjugate (kp : k+2 = p) (pr : Nat.Prime p) (big : 5 ≤ p)
    (ψ : AddChar (ZMod p) ℂ) (prim : IsPrimitiveRoot (ψ 1) p) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (phase k ^ 2) = (ψ 2)^2 := by
  let : NeZero p := ⟨pr.ne_zero⟩
  have a : IsPrimitiveRoot (phase k ^ 2) p := kp ▸ phase_primitive k
  have b : IsPrimitiveRoot (ψ 2 ^ 2) p := by
    have e : ψ 2 ^ 2 = ψ 1 ^ 4 := by
      rw [← map_nsmul_eq_pow,← map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul]
      norm_num
    rw [e]
    exact prim.pow_of_coprime _ (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide) big)).symm
  exact a.exists_aut b

theorem twist_evenWeight (k : ℕ) (i : Fin (k/2+1)) :
    twist k (evenWeight k i) = ((phase k ^ 2) ^ (i.val*(i.val+1)))⁻¹ := by
  rw [twist,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_neg]
  simp only [evenWeight,Function.Embedding.coeFn_mk]
  push_cast
  congr 1
  rw [← div_div]
  ring

/-- At every odd level greater than one, the twist of weight two
has the full order, even when the conductor is composite. -/
theorem twist_two_primitive (odd : k % 2 = 1) (pos : 3 ≤ k) :
    IsPrimitiveRoot (twist k (evenWeight k ⟨1,by omega⟩)) (k+2) := by
  rw [twist_evenWeight]
  exact ((phase_primitive k).pow_of_coprime 2
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))).inv

namespace EvenRows
variable {z q : ℂ}

def bracket (q : ℂ) (n : ℕ) : ℂ := (q^n - (q^n)⁻¹) / (q - q⁻¹)

theorem square_root (odd : k % 2 = 1) (h : IsPrimitiveRoot z (k+2)) :
    (z ^ ((k+3)/2)) ^ 2 = z := by
  rw [← pow_mul, show (k+3)/2 * 2 = k+2+1 by omega, pow_succ, h.pow_eq_one, one_mul]

theorem square_root_of_square (odd : k % 2 = 1) (h : IsPrimitiveRoot z (k+2)) :
    (z ^ 2) ^ ((k+3)/2) = z := by
  rw [← pow_mul,mul_comm 2,pow_mul,square_root odd h]

theorem bracket_inv (q : ℂ) (n : ℕ) : bracket q⁻¹ n = bracket q n := by
  simp only [bracket,inv_pow,inv_inv]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem bracket_eq_of_sq_eq_sq {q w : ℂ} (e : q ^ 2 = w ^ 2) {n : ℕ} (hn : Odd n) :
    bracket q n = bracket w n := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a | a
  · rw [a]
  rw [a,bracket,bracket,hn.neg_pow,inv_neg,inv_neg,neg_sub_neg,neg_sub_neg]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem row_three (prim : IsPrimitiveRoot (q^2) (k+2)) {n : ℕ} (pos : 0 < n) (lt : n < k+2) :
    bracket (q^n) 3 = 1 + (q^2)^n + ((q^2)^n)⁻¹ := by
  have nq : q ≠ 0 := fun z => prim.ne_zero (by omega) (by rw [z];simp)
  have nz : q^n - (q^n)⁻¹ ≠ 0 := by
    intro e
    apply Nat.not_dvd_of_pos_of_lt pos lt
    apply prim.dvd_of_pow_eq_one
    rw [← pow_mul,mul_comm,pow_mul,sq]
    exact (congrArg (q^n * ·) (sub_eq_zero.mp e)).trans (mul_inv_cancel₀ (pow_ne_zero n nq))
  rw [bracket,div_eq_iff nz,← pow_mul q 2 n,mul_comm 2 n,pow_mul q n 2]
  generalize hx : q^n = x
  have a : x ≠ 0 := hx ▸ pow_ne_zero n nq
  field_simp
  ring

theorem trace_iff {x y : ℂ} (a : x ≠ 0) (b : y ≠ 0) :
    1 + x + x⁻¹ = 1 + y + y⁻¹ ↔ x = y ∨ x = y⁻¹ := by
  rw [add_assoc,add_assoc,add_right_inj,add_inv_eq_add_inv_iff a b]

end EvenRows

theorem phase_sin (k n : ℕ) :
    (Real.sin (Real.pi * n / (k+2:ℝ)) : ℂ) =
      (phase k ^ n - (phase k ^ n)⁻¹) * Complex.I / 2 := by
  rw [Complex.ofReal_sin,Complex.sin,phase,← Complex.exp_nat_mul,← Complex.exp_neg]
  push_cast
  congr 4 <;> ring

theorem phase_qdim (k : ℕ) (i : Fin (k/2+1)) :
    (qdim k (evenWeight k i) : ℂ) =
      (phase k ^ (2*i.val+1) - (phase k ^ (2*i.val+1))⁻¹) / (phase k - (phase k)⁻¹) := by
  rw [qdim_eq_div_sin,Complex.ofReal_div]
  have a := phase_sin k (2*i.val+1)
  have b := phase_sin k 1
  simp only [Nat.cast_one,mul_one,pow_one] at b
  rw [Nat.cast_add,Nat.cast_one] at a
  change (Real.sin (Real.pi * ((↑(2*i.val : ℕ):ℝ)+1) / (k+2:ℝ)) : ℂ) / _ = _
  rw [a,b,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),
    mul_div_mul_right _ _ Complex.I_ne_zero]

variable {ψ : AddChar (ZMod p) ℂ} {σ : ℂ ≃ₐ[ℚ] ℂ}

theorem phase_dimension (eq : σ (phase k ^ 2) = (ψ 2)^2) (i : Fin (k/2+1)) :
    σ (qdim k (evenWeight k i) : ℂ) = sine ψ (index p k i) / sine ψ 1 := by
  have a : ψ (2*index p k i) = ψ 2 ^ (2*i.val+1) := by
    rw [← map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
    simp [index,evenWeight]
  rw [phase_qdim,map_div₀,map_sub,map_sub,map_inv₀,map_inv₀,map_pow,
    sine,sine,map_neg_eq_inv,map_neg_eq_inv,a,mul_one]
  rw [map_pow] at eq
  exact EvenRows.bracket_eq_of_sq_eq_sq eq (show Odd (2*i.val+1) from ⟨_,rfl⟩)

theorem phase_twist (eq : σ (phase k ^ 2) = (ψ 2)^2) (i : Fin (k/2+1)) :
    σ (twist k (evenWeight k i)) = ψ (1 - index p k i ^ 2) := by
  rw [twist_evenWeight,map_inv₀,map_pow,eq,← map_nsmul_eq_pow,← map_nsmul_eq_pow,← map_neg_eq_inv]
  simp only [index,evenWeight,Function.Embedding.coeFn_mk,nsmul_eq_mul]
  push_cast
  congr 1
  ring

end CatLib.Transitive
