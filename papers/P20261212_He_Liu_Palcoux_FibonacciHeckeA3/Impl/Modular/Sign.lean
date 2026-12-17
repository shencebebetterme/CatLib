/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Wind

/-! # The quadratic sign of the difference of the first two columns

On the difference, a winding by a unit modulo sixty acts with its
quadratic character modulo five. This follows from the chosen golden
ratio embedding and the sum of the five fifth roots of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular.Datum
open scoped goldenRatio
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (a : Datum)

private theorem sign_phi (n b : ℕ) (hn : n * b % 60 = 1) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (p : σ a.z = a.z^n) :
    2 * σ (φ : ℂ) - 1 =
      (if n % 5 = 1 ∨ n % 5 = 4 then (1 : ℂ) else -1) * (2 * (φ : ℂ) - 1) := by
  let w := a.z ^ 12
  have root : w ^ 5 = 1 := by rw [show w = a.z^12 from rfl,← pow_mul]; exact a.prim.pow_eq_one
  have ne : w ≠ 1 := fun h => (by decide : ¬ 60 ∣ 12) ((a.prim.pow_eq_one_iff_dvd 12).mp h)
  have sum : 1 + w + w^2 + w^3 + w^4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination root
  have emb : (φ : ℂ) = 1 + w + w^4 := by
    rw [a.emb,show w = a.z^12 from rfl,← pow_mul]
  have pow : σ w = w ^ (n % 5) := by
    have e : σ w = w ^ n := by
      rw [show w = a.z^12 from rfl,map_pow,p,← pow_mul,mul_comm,← pow_mul]
    rw [e]
    calc
      _ = w ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,root,one_pow,mul_one]
  have red (k : ℕ) : (w^k)^4 = w^((k*4)%5) := by
    rw [← pow_mul]
    calc
      _ = w ^ (k*4 % 5 + 5 * (k*4 / 5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,root,one_pow,mul_one]
  have nz : n % 5 ≠ 0 := by
    intro h
    have q : 5 ∣ n*b % 60 :=
      (Nat.dvd_mod_iff (by decide : 5 ∣ 60)).mpr
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
    rw [hn] at q
    exact (by decide : ¬ 5 ∣ 1) q
  rw [emb,map_add,map_add,map_one,map_pow σ w 4,pow,red]
  rcases (show n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 by omega) with h | h | h | h <;>
    norm_num [h] <;> first | ring1 | linear_combination 2 * sum

private theorem sign_sub (n b : ℕ) (hn : n * b % 60 = 1) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (p : σ a.z = a.z^n) (i : Label) :
    σ (col 0 i) - σ (col 1 i) =
      (if n % 5 = 1 ∨ n % 5 = 4 then (1 : ℂ) else -1) * (col 0 i - col 1 i) := by
  have pair := (show ∀ x, scaledSKey x 1 =
      ((scaledSKey x 0).1 + (scaledSKey x 0).2, -(scaledSKey x 0).2) by decide +kernel) i
  have e : col 0 i - col 1 i = ((scaledSKey i 0).2 : ℂ) * (2 * (φ : ℂ) - 1) := by
    rw [col_eq,col_eq,pair]
    simp only [Int.cast_add,Int.cast_neg]
    ring
  rw [← map_sub,e,map_mul,map_intCast,map_sub,map_mul,map_one,map_ofNat,
    a.sign_phi n b hn σ p]
  ring

theorem wind_sub (n b : ℕ) (hn : n * b % 60 = 1) (i : Label) :
    ∑ j, a.S i j * ((a.t j ^ n)⁻¹ * (col 0 j - col 1 j)) =
      (if n % 5 = 1 ∨ n % 5 = 4 then (1 : ℂ) else -1) *
        (a.t i ^ b * (col 0 i - col 1 i)) := by
  obtain ⟨σ,p⟩ := power n b hn
  have get (j : Fin 7) (hj : a.Column j) :
      ∑ k, a.S i k * ((a.t k ^ n)⁻¹ * σ (col j k)) = a.t i ^ b * col j i := by
    simp_rw [← hj _]
    exact a.wind_point n b hn σ p _ i ((a.twist_one _).mpr
      ((show ∀ x, twistExponent (twistOne x) = 0 by decide) j))
  rw [mul_sub (a.t i ^ b),← get 0 a.column0,← get 1 a.column1,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub,← mul_sub,a.sign_sub n b hn σ (p _ a.prim.pow_eq_one)]
  split <;> ring

end CatLib.MoritaClassification.Modular.Datum
