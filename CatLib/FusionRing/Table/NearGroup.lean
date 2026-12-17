/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.BasedRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Fusion rules with one simple object outside a group

An embedded group of basis elements of corank one forces the near-group fusion rules.
The coefficient of the exceptional object in its own square is an unrestricted natural number.
-/

@[expose] public section

namespace CatLib.FusionTable

variable {n : ℕ} {t : CatLib.FusionTable n} {u : Fin n} {d : Fin n → Fin n}

/-- If all labels except `x` form a group under the given fusion multiplication,
then `gx=x=xg` and `x² = ∑ g + m x`, with `m = t x x x`. -/
theorem Laws.nearGroup {G : Type*} [Group G] (h : t.Laws u d)
    (e : G ↪ Fin n) (x : Fin n) (hunit : e 1 = u) (hout : ∀ g, e g ≠ x)
    (hall : ∀ i, i = x ∨ ∃ g, e g = i)
    (hmul : ∀ a b k, t (e a) (e b) k = if e (a * b) = k then 1 else 0) :
    d x = x ∧
    (∀ a k, t (e a) x k = if x = k then 1 else 0) ∧
    (∀ a k, t x (e a) k = if x = k then 1 else 0) ∧
    ∀ k, t x x k = if k = x then t x x x else 1 := by
  have reciprocity := h.reciprocity
  obtain ⟨leftUnit, _, inv, pair, anti, assoc⟩ := h
  have groupDual (a : G) : d (e a) = e a⁻¹ := by
    have hpair := pair (e a) (e a⁻¹)
    rw [hmul] at hpair
    simpa [hunit] using hpair.symm
  have dx : d x = x := by
    rcases hall (d x) with h | ⟨a, ha⟩
    · exact h
    · exact False.elim (hout a⁻¹ ((groupDual a).symm.trans ((congrArg d ha).trans (inv x))))
  have outcoeff (a : G) (k : Fin n) :
      t (e a) x k = if k = x then t (e a) x x else 0 := by
    rcases hall k with rfl | ⟨b, rfl⟩
    · simp
    · rw [reciprocity, groupDual, hmul]
      simp [hout]
  have fixed (a : G) : t (e a) x x = 1 := by
    have ha := assoc (e a⁻¹) (e a) x x
    simp only [hmul, inv_mul_cancel, hunit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, leftUnit] at ha
    conv at ha => rhs; arg 2; ext k; rw [outcoeff a k]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ha
    exact Nat.eq_one_of_mul_eq_one_right ha.symm
  have left (a : G) (k : Fin n) : t (e a) x k = if x = k then 1 else 0 := by
    rw [outcoeff, fixed]
    by_cases h : k = x <;> simp [h, Ne.symm]
  have right (a : G) (k : Fin n) : t x (e a) k = if x = k then 1 else 0 := by
    rw [anti, groupDual, dx, left]
    have iff' : x = d k ↔ x = k := ⟨fun h => by simpa [dx, inv] using congrArg d h,
      fun h => h.symm ▸ dx.symm⟩
    simp only [iff']
  refine ⟨dx, left, right, fun k => ?_⟩
  rcases hall k with rfl | ⟨a, rfl⟩
  · simp
  · rw [reciprocity, dx, right]
    simp [hout]

/-- The one-sided test used to count invertible labels in the finite tables. -/
def InvertibleLabel (t : CatLib.FusionTable n) (u : Fin n) (d : Fin n → Fin n) (a : Fin n) : Prop :=
  ∀ k, t a (d a) k = if k = u then 1 else 0

private theorem invertible_iff_orthogonal (h : t.Laws u d) (a : Fin n) :
    t.InvertibleLabel u d a ↔ t.regular a * (t.regular a).transpose = 1 := by
  rw [← h.regular_dual, h.regular_mul]
  constructor
  · intro ha
    change ∀ k, t a (d a) k = if k = u then 1 else 0 at ha
    simp only [ha, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, h.regular_unit]
  · intro ha k
    have hk := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M k u) ha
    simp only [Matrix.sum_apply, Matrix.smul_apply, regular, h.rightUnit, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, smul_ite, smul_zero, zsmul_one, Int.cast_id, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.one_apply] at hk
    split_ifs at hk ⊢ <;> omega

private theorem single_of_sum_squares (f : Fin n → ℕ) (h : ∑ k, (f k) ^ 2 = 1) :
    ∃ b, ∀ k, f k = if b = k then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ 0 := by
    by_contra! hz
    simp [hz] at h
  have hbval : f b = 1 := by
    have hle := Finset.single_le_sum (f := fun i => (f i)^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hs : f b ≤ f b ^ 2 := by simpa only [sq] using Nat.le_mul_self (f b)
    omega
  have hs := Finset.sum_erase_add (f := fun i => (f i)^2) Finset.univ (Finset.mem_univ b)
  rw [h, hbval] at hs
  have hz : ∑ i ∈ Finset.univ.erase b, (f i)^2 = 0 := by omega
  refine ⟨b, fun k => ?_⟩
  by_cases hk : b = k
  · simpa [← hk] using hbval
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le ((f i)^2))).mp hz k
      (by simp [Ne.symm hk])
    simpa [hk] using this

/-- Multiplication by an invertible basis element takes a simple to a single simple,
with coefficient one. One-sided invertibility suffices by direct finiteness of square matrices. -/
theorem Laws.invertible_mul_simple (h : t.Laws u d) {a : Fin n} (ha : t.InvertibleLabel u d a)
    (x : Fin n) : ∃ b, ∀ k, t a x k = if b = k then 1 else 0 := by
  have hmat := mul_eq_one_comm.mp ((invertible_iff_orthogonal h a).mp ha)
  have hxx := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M x x) hmat
  apply single_of_sum_squares
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, regular] at hxx
  exact_mod_cast (by simpa only [sq] using hxx : ∑ k, (t a x k : ℤ) ^ 2 = 1)

/-- The near-group normal form under the intrinsic hypothesis that precisely one label
fails the one-sided invertibility test. No group structure or subgroup is supplied. -/
theorem Laws.one_noninvertible (h : t.Laws u d) (x : Fin n)
    (hx : ¬ t.InvertibleLabel u d x) (hrest : ∀ a, a ≠ x → t.InvertibleLabel u d a) :
    d x = x ∧
    (∀ a, a ≠ x → ∀ k, t a x k = if x = k then 1 else 0) ∧
    (∀ a, a ≠ x → ∀ k, t x a k = if x = k then 1 else 0) ∧
    ∀ k, t x x k = if k = x then t x x x else 1 := by
  have dx : d x = x := by
    by_contra he
    apply hx
    rw [invertible_iff_orthogonal h]
    have hh := (invertible_iff_orthogonal h (d x)).mp (hrest _ he)
    rw [h.regular_dual, Matrix.transpose_transpose] at hh
    exact mul_eq_one_comm.mp hh
  have left (a) (ha : a ≠ x) (k) : t a x k = if x = k then 1 else 0 := by
    obtain ⟨b, hb⟩ := h.invertible_mul_simple (hrest _ ha) x
    have mulB : t.regular a * t.regular x = t.regular b := by
      rw [h.regular_mul]
      simp [hb]
    have hbx : b = x := by
      by_contra hn
      have ha₁ := (invertible_iff_orthogonal h a).mp (hrest a ha)
      have ha₂ := mul_eq_one_comm.mp ha₁
      have hb₁ := (invertible_iff_orthogonal h b).mp (hrest b hn)
      have cancel : (t.regular a).transpose * t.regular b = t.regular x := by
        rw [← mulB, ← Matrix.mul_assoc, ha₂, Matrix.one_mul]
      apply hx
      rw [invertible_iff_orthogonal h, ← cancel, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (t.regular b), hb₁, Matrix.one_mul, ha₂]
    simpa [hbx] using hb k
  have right (a) (ha : a ≠ x) (k) : t x a k = if x = k then 1 else 0 := by
    have hda : d a ≠ x := fun z => ha (by simpa [h.dual_involutive, dx] using congrArg d z)
    rw [h.dual_mul, dx, left _ hda]
    have iff' : x = d k ↔ x = k := ⟨fun z => by simpa [dx, h.dual_involutive] using congrArg d z,
      fun z => z.symm ▸ dx.symm⟩
    simp only [iff']
  refine ⟨dx, left, right, fun k => ?_⟩
  by_cases hk : k = x
  · simp [hk]
  · rw [h.reciprocity, dx, right _ hk]
    simp [hk]

end CatLib.FusionTable
