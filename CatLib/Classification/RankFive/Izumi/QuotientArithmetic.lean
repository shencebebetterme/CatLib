/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:47 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Quadratic

/-! # Dimensions of simple objects after deequivariantization

An induction column has squared norm at most two, and its coefficients
agree on the orbits of tensoring by the involution. Splitting the sum
of squares in the basis `1,d` then determines the rank of the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open scoped Classical
open Row
set_option maxHeartbeats 600000

theorem Row.quotient_dimensions (r : Row) {d : ℝ} (pos : 0 < d)
    (dim : size r = 2 * d) (norm : ∑ i, (r i : ℝ)^2 ≤ 2)
    (u : r 0 = r 1) (x : r 3 = r 4) : d = 1 ∨ d = heavyDim := by
  rw [Fin.sum_univ_five,u,x] at norm
  have lim : 2*(r 1)^2+(r 2)^2+2*(r 4)^2 ≤ 2 := by
    exact_mod_cast (show 2*(r 1 : ℝ)^2+(r 2 : ℝ)^2+2*(r 4 : ℝ)^2 ≤ 2 by linarith)
  have b : r 1 + r 2 + r 4 ≤ 1 := by
    have sq (n : ℕ) : n ≤ n^2 := Nat.le_self_pow (by decide) _
    have t : r 2 ≤ 1 := by by_contra! h; nlinarith
    have := sq (r 1)
    have := sq (r 4)
    have := sq (r 2)
    omega
  simp only [size,light,heavy,u,x] at dim
  have cases : r 1 = 0 ∧ r 2 = 0 ∧ r 4 = 0 ∨
      r 1 + r 2 = 1 ∧ r 4 = 0 ∨ r 1 = 0 ∧ r 2 = 0 ∧ r 4 = 1 := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b⟩|⟨a,b,c⟩
  · simp [a,b,c] at dim
    linarith
  · left
    norm_num [b] at dim
    have eq : (r 1 : ℝ) + r 2 = 1 := by exact_mod_cast a
    linarith
  · right
    norm_num [a,b,c] at dim
    linarith

theorem quotient_count {I : Type*} [Fintype I] (d : I → ℝ)
    (shapes : ∀ i, d i = 1 ∨ d i = heavyDim)
    (sum : ∑ i, (d i)^2 = 24 + 12 * Real.sqrt 3) : Nat.card I = 4 := by
  let S := Finset.univ.filter (fun i => d i = heavyDim)
  have sq (i : I) : d i ^ 2 = 1 + (if d i = heavyDim then 2 + 6 * heavyDim else 0) := by
    split
    · next eq => rw [eq,heavyDim_sq]; ring
    · next ne => rw [(shapes i).resolve_right ne]; norm_num
  simp only [sq,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,mul_one] at sum
  have e : ((Fintype.card I + 2 * S.card : ℤ) : ℂ) +
      ((6 * S.card : ℤ) : ℂ) * heavyDim = ((6 : ℤ) : ℂ) + ((6 : ℤ) : ℂ) * (heavyDim : ℂ) := by
    change (Fintype.card I : ℝ) + (S.card * 2 + S.card * (6 * heavyDim)) = _ at sum
    have g : (Fintype.card I : ℝ) + 2 * S.card + 6 * S.card * heavyDim = 6 + 6 * heavyDim := by
      unfold heavyDim at *
      linarith
    have gg := congrArg Complex.ofReal g
    push_cast at gg ⊢
    exact gg
  obtain ⟨a,b⟩ := coordinates e
  rw [Nat.card_eq_fintype_card]
  omega

end CatLib.RankFive.Izumi
