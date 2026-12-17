/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:24:53 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryBasisField
public import Mathlib.GroupTheory.Index

/-! # The trace-zero line of a finite quadratic field

Multiplication by a nonzero skew element identifies the fixed field
with the trace kernel. The trace map has image the fixed field, giving
the cardinality of both spaces without a choice of subfield.
-/

public section
namespace CatLib.Unitary
variable {F : Type*} [Field F] [Finite F] [StarRing F] {Q : ℕ}
    (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q)

include hq card star_pow

theorem exists_skew : ∃ t : F, star t + t = 0 ∧ t ≠ 0 := by
  obtain ⟨x,ne⟩ := exists_not_fixed hq card star_pow
  exact ⟨star x - x, by rw [star_sub, star_star]; abel, sub_ne_zero.mpr ne⟩

theorem exists_trace (c : F) (hc : star c = c) : ∃ x : F, star x + x = c := by
  obtain ⟨z,hz⟩ : ∃ z : F, star z + z ≠ 0 := by
    by_contra! all
    obtain ⟨x,ne⟩ := exists_not_fixed hq card star_pow
    have h := congrArg (fun y => y*x) (all 1)
    simp only [star_one, add_mul, one_mul, zero_mul] at h
    exact ne (add_right_cancel ((all x).trans h.symm))
  refine ⟨z * (c / (star z + z)), ?_⟩
  have h : star (c / (star z + z)) = c / (star z + z) := by
    rw [star_div₀, hc, star_add, star_star, add_comm z]
  rw [star_mul, h, mul_comm z, ← mul_add, div_mul_cancel₀ _ hz]

theorem trace_card : Nat.card {x : F // star x + x = 0} = Q := by
  obtain ⟨t,ht,ne⟩ := exists_skew hq card star_pow
  have neg : star t = -t := eq_neg_of_add_eq_zero_left ht
  let tr : F →+ F :=
    { toFun x := star x + x
      map_zero' := by simp
      map_add' := by intro x y; rw [star_add]; abel }
  have eq (x : F) : x ∈ tr.range ↔ star x = x := by
    constructor
    · rintro ⟨y,rfl⟩
      change star (star y + y) = star y + y
      rw [star_add, star_star, add_comm]
    · exact exists_trace hq card star_pow x
  let e : tr.range ≃ tr.ker :=
    { toFun x := ⟨t * x.val, by
        change star (t * x.val) + t * x.val = 0
        rw [star_mul, (eq _).mp x.property, neg, mul_neg, mul_comm, neg_add_cancel]⟩
      invFun y := ⟨y.val / t, (eq _).mpr (by
        have a : star y.val = -y.val := eq_neg_of_add_eq_zero_left y.property
        rw [star_div₀, a, neg, neg_div_neg_eq])⟩
      left_inv x := Subtype.ext (mul_div_cancel_left₀ _ ne)
      right_inv y := Subtype.ext (mul_div_cancel₀ _ ne) }
  have size := AddSubgroup.card_ker_mul_card_range tr
  rw [Nat.card_congr e, card] at size
  change Nat.card tr.ker = Q
  nlinarith

omit hq card star_pow in
theorem exists_diff_norm (large : 3 ≤ Q) (size : Nat.card F = Q ^ 2)
    (frob : ∀ x : F, star x = x ^ Q) :
    ∃ t b a : F, star t + t = 0 ∧ t ≠ 0 ∧ b ≠ 0 ∧
      star b + b + star a * a = 0 ∧ star t * t ≠ star b * b := by
  have card := size
  have star_pow := frob
  have hq : 2 ≤ Q := by omega
  obtain ⟨t,ht,ne⟩ := exists_skew hq card star_pow
  have lt : Q+1 < Nat.card Fˣ := by
    rw [Nat.card_units, card]
    have : Q + 2 < Q ^ 2 := by nlinarith
    omega
  obtain ⟨g,hg⟩ := exists_pow_ne_one_of_isCyclic (by omega : Q+1 ≠ 0) lt
  let b : F := t * g
  have fixed : star (-(star b + b)) = -(star b + b) := by
    rw [star_neg, star_add, star_star, add_comm]
  obtain ⟨a,ha⟩ := exists_norm_eq hq card star_pow fixed
  refine ⟨t,b,a,ht,ne,mul_ne_zero ne g.ne_zero,by rw [ha,add_neg_cancel],?_⟩
  intro same
  have e : star t * t * 1 = star t * t * (star (g : F) * g) := by
    rw [mul_one]
    apply same.trans
    dsimp [b]
    rw [star_mul]
    ac_rfl
  have h := (mul_left_cancel₀ (mul_ne_zero (star_ne_zero.mpr ne) ne) e).symm
  apply hg
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ, ← star_pow, h]

end CatLib.Unitary
