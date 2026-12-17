/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Galois

/-! # Power translates of a twist-one column

Applying a power automorphism to the braid relation and using the
squared-twist symmetry gives the inverse residue in the twist on
the output. This is the column version of the congruence identity
in Palcoux, Theorem 9.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
namespace Modular.Datum
variable (a : Datum)

theorem power (n b : ℕ) (hn : n*b%60=1) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : ℂ, x^60 = 1 → σ x = x^n := by
  apply CyclotomicProjection.power_automorphism (by decide)
  have h : Nat.gcd 60 n ∣ n*b%60 :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_left 60 n)).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right 60 n) b)
  rw [hn] at h
  exact Nat.dvd_one.mp h

theorem period (i : Label) : a.t i ^ 60 = 1 := by
  rw [t,← pow_mul,mul_comm,pow_mul,a.prim.pow_eq_one,one_pow]

theorem wind_point (n b : ℕ) (hn : n*b%60=1) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (pow : ∀ x : ℂ, x^60 = 1 → σ x = x^n) (j i : Label) (hj : a.t j = 1) :
    ∑ k, a.S i k * ((a.t k ^ n)⁻¹ * σ (60 * a.S k j)) =
      a.t i ^ b * (60 * a.S i j) := by
  obtain ⟨π,ε,sg,move,tw⟩ := a.galois σ
  obtain ⟨u,rfl⟩ := π.surjective i
  have tb : a.t (π u) ^ b = σ (a.t u) := by
    have v : a.t (π u) = σ (σ (a.t u)) := (tw u).symm
    have p : σ (a.t u) ^ 60 = 1 := by rw [← map_pow,a.period,map_one]
    rw [v,pow _ p,← pow_mul,← Nat.mod_add_div (n*b) 60,hn,pow_add,pow_one,pow_mul,
      p,one_pow,mul_one]
  have e : ε u ≠ 0 := by rcases sg u with s | s <;> simp [s]
  apply mul_left_cancel₀ e
  have h := congrArg σ (a.braid u j)
  rw [hj,mul_one,map_sum,map_mul,a.symm u j,move] at h
  rw [Finset.mul_sum,tb]
  calc
    _ = 60 * ∑ k, σ ((a.S u k * (a.t k)⁻¹) * a.S k j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [a.symm u k,a.symm (π u) k,map_mul,map_ofNat,map_mul,map_mul,move,move,map_inv₀,
        pow _ (a.period k)]
      ring
    _ = _ := by rw [h,a.symm j]; ring

theorem fixed_sum (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Label) :
    σ (col 0 i) + σ (col 1 i) = col 0 i + col 1 i := by
  have pair := (show ∀ x, scaledSKey x 1 =
      ((scaledSKey x 0).1 + (scaledSKey x 0).2, -(scaledSKey x 0).2) by decide +kernel) i
  rw [col_eq,col_eq,pair]
  simp only [Int.cast_add,Int.cast_neg,map_add,map_neg,map_mul,map_intCast]
  ring

theorem wind (h1 : a.Column 1) (h2 : a.Column 2) (n b : ℕ) (hn : n * b % 60 = 1) (i : Label) :
    ∑ j, a.S i j * ((a.t j ^ n)⁻¹ * (col 0 j + col 1 j + 2 * col 2 j)) =
      a.t i ^ b * (col 0 i + col 1 i + 2 * col 2 i) := by
  obtain ⟨σ,p⟩ := power n b hn
  have get (j : Fin 7) (hj : a.Column j) :
      ∑ k, a.S i k * ((a.t k ^ n)⁻¹ * σ (col j k)) = a.t i ^ b * col j i := by
    simp_rw [← hj _]
    exact a.wind_point n b hn σ p _ i ((a.twist_one _).mpr
      ((show ∀ x, twistExponent (twistOne x) = 0 by decide) j))
  have f (k : Label) : σ (col 2 k) = col 2 k := by
    rw [← h2,map_mul,map_ofNat]
    exact congrArg (60 * ·) (a.fixed_B σ k)
  have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (get 0 a.column0) (get 1 h1))
    (congrArg (2 * ·) (get 2 h2))
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib] at e
  refine Eq.trans ?_ (e.trans (by ring))
  apply Finset.sum_congr rfl
  intro k _
  rw [← fixed_sum σ k,f]
  ring

end Modular.Datum
end CatLib.MoritaClassification
