/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:32 +08:00
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # A small row forced by the induction Gram matrix of the icosahedral rule

In a central restriction write `u` for the vacuum multiplicity, `v` for
the combined multiplicity of the two degree-three simples, and `z,w`
for the degree-four and degree-five multiplicities. The ten second
moments give the total of every quadratic expression in these entries.

If every row had dimension at least six, each of three successive
quadratic expressions would be nonnegative on every row. Bounding
each summand by its total then forces a fourth expression to be
nonnegative everywhere, although its total is minus one.
-/

@[expose] public section
namespace CatLib.RankFive.RepA5
open Finset

private def first (u z : ℤ) := 3 * (u*u) - u*z
private def second (u z w : ℤ) := 2 * (u*z) - u*w + 2 * (z*z) - 3 * (z*w) + w*w
private def third (u v z w : ℤ) :=
  4 * (u*w) - 4 * (u*u) - 2 * (u*z) + v*v - 5 * (v*z) + 2 * (v*w) + 6 * (z*z) - 4 * (z*w)
private def last (u v z w : ℤ) := u*u + u*v - u*w + v*z - v*w - 2 * (z*z) + 2 * (z*w)

set_option maxHeartbeats 2000000 in
private theorem row_signs :
    ∀ a : Fin 3, ∀ b : Fin 7, ∀ c : Fin 5, ∀ d : Fin 6,
      6 ≤ a.val + 3*b.val + 4*c.val + 5*d.val →
      a.val + 3*b.val + 4*c.val + 5*d.val ∣ 60 →
      let u : ℤ := a.val
      let v : ℤ := b.val
      let z : ℤ := c.val
      let w : ℤ := d.val
      u*z ≤ 3 → z*z - 2*(z*w) + w*w ≤ 8 →
      0 ≤ first u z ∧ (first u z ≤ 9 →
      0 ≤ second u z w ∧ (second u z w ≤ 9 →
      0 ≤ third u v z w ∧ (third u v z w ≤ 24 → 0 ≤ last u v z w))) := by
  decide +kernel

variable {I : Type*} {S : Finset I}

private theorem bound {f : I → ℤ} {m : ℤ} (s : ∑ i ∈ S, f i = m)
    (p : ∀ i ∈ S, 0 ≤ f i) (i : I) (hi : i ∈ S) : f i ≤ m :=
  (single_le_sum p hi).trans_eq s

private theorem root_bound {a b : ℕ} {n : ℤ} (le : (a : ℤ)*a ≤ n)
    (small : n < (b : ℤ)*b) : a < b := by
  by_contra! h
  have lo : (b : ℤ) ≤ a := by exact_mod_cast h
  exact small.not_ge ((mul_self_le_mul_self (Int.natCast_nonneg _) lo).trans le)

set_option maxHeartbeats 800000 in
/-- The non-vacuum Gram matrix forces a row of dimension below six. -/
theorem small_row (u v z w : I → ℕ)
    (div : ∀ i ∈ S, u i + 3*v i + 4*z i + 5*w i ∣ 60)
    (uu : ∑ i ∈ S, (u i : ℤ) * u i = 4)
    (uv : ∑ i ∈ S, (u i : ℤ) * v i = 6)
    (uz : ∑ i ∈ S, (u i : ℤ) * z i = 3)
    (uw : ∑ i ∈ S, (u i : ℤ) * w i = 5)
    (vv : ∑ i ∈ S, (v i : ℤ) * v i = 42)
    (vz : ∑ i ∈ S, (v i : ℤ) * z i = 22)
    (vw : ∑ i ∈ S, (v i : ℤ) * w i = 28)
    (zz : ∑ i ∈ S, (z i : ℤ) * z i = 19)
    (zw : ∑ i ∈ S, (z i : ℤ) * w i = 19)
    (ww : ∑ i ∈ S, (w i : ℤ) * w i = 27) :
    ∃ i ∈ S, u i + 3*v i + 4*z i + 5*w i < 6 := by
  by_contra! big
  have gap : ∑ i ∈ S, ((z i : ℤ)*z i - 2*((z i:ℤ)*w i) + (w i : ℤ)*w i) = 8 := by
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,zz,zw,ww]
    norm_num
  have s₁ : ∑ i ∈ S, first (u i) (z i) = 9 := by
    simp only [first,sum_sub_distrib,← mul_sum,uu,uz]
    norm_num
  have s₂ : ∑ i ∈ S, second (u i) (z i) (w i) = 9 := by
    simp only [second,sum_add_distrib,sum_sub_distrib,← mul_sum,uz,uw,zz,zw,ww]
    norm_num
  have s₃ : ∑ i ∈ S, third (u i) (v i) (z i) (w i) = 24 := by
    simp only [third,sum_add_distrib,sum_sub_distrib,← mul_sum,uu,uz,uw,vv,vz,vw,zz,zw]
    norm_num
  have s₄ : ∑ i ∈ S, last (u i) (v i) (z i) (w i) = -1 := by
    simp only [last,sum_add_distrib,sum_sub_distrib,← mul_sum,uu,uv,uw,vz,vw,zz,zw]
    norm_num
  have bg := bound gap (fun j _ => by nlinarith only [sq_nonneg ((z j : ℤ) - w j)])
  have c := bound uz (fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have good (i : I) (hi : i ∈ S) := row_signs
    ⟨u i,root_bound (bound uu (fun _ _ => mul_self_nonneg _) i hi) (by decide)⟩
    ⟨v i,root_bound (bound vv (fun _ _ => mul_self_nonneg _) i hi) (by decide)⟩
    ⟨z i,root_bound (bound zz (fun _ _ => mul_self_nonneg _) i hi) (by decide)⟩
    ⟨w i,root_bound (bound ww (fun _ _ => mul_self_nonneg _) i hi) (by decide)⟩
    (big i hi) (div i hi) (c i hi) (bg i hi)
  have b₁ := bound s₁ (fun i hi => (good i hi).1)
  have step₂ i hi := (good i hi).2 (b₁ i hi)
  have b₂ := bound s₂ (fun i hi => (step₂ i hi).1)
  have step₃ i hi := (step₂ i hi).2 (b₂ i hi)
  have b₃ := bound s₃ (fun i hi => (step₃ i hi).1)
  have p : (0 : ℤ) ≤ -1 := s₄ ▸ sum_nonneg fun i hi => (step₃ i hi).2 (b₃ i hi)
  exact (by decide : ¬ (0 : ℤ) ≤ -1) p

end CatLib.RankFive.RepA5
