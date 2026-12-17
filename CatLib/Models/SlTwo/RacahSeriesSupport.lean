/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:01:44 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFrame

/-! # Support of the symmetric Racah series

Nonvanishing forces a common integer between the four lower and four
upper bounds. For faces of even perimeter this gives all twelve triangle
inequalities and four level bounds. This argument works for integer
labels before restricting the sum to the alcove.
-/

@[expose] public section
namespace CatLib.SlTwo.Racah

variable {k : ℕ}

/-- A level-`k` triangle in integer coordinates, with parity kept separate. -/
def Tri (k : ℕ) (a b c : ℤ) : Prop :=
  a+b+c ≤ 2*(k : ℤ) ∧ a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b

/-- The inequalities alone put all three vertices in the level alcove. -/
theorem Tri.bounds {a b c : ℤ} (h : Tri k a b c) :
    0 ≤ a ∧ a ≤ k ∧ 0 ≤ b ∧ b ≤ k ∧ 0 ≤ c ∧ c ≤ k := by
  unfold Tri at h
  omega

/-- On weights, the triangle and parity conditions recover the actual fusion channel. -/
theorem Tri.allows {a b c : Weight k} (h : Tri k a.val b.val c.val)
    (he : Even ((a.val : ℤ) + b.val + c.val)) : (channels k).allows a b c := by
  rw [allows_iff, fusion_eq_one_iff]
  unfold Tri at h
  obtain ⟨n, hn⟩ := he
  exact ⟨by omega, ⟨n.toNat, by omega⟩, by omega, by omega, by omega⟩

/-- A nonzero series has a point in the intersection of its eight bounds. -/
theorem Frame.sum_support {w : Frame} (hn : w.sum k ≠ 0) :
    ∃ v : ℤ, w.i ≤ v ∧ w.j ≤ v ∧ w.r ≤ v ∧ w.s ≤ v ∧
      v ≤ w.l ∧ v ≤ w.m ∧ v ≤ w.u ∧ v ≤ w.v := by
  have ex : ∃ v, kernel k w.i w.j w.r w.s w.l w.m w.u w.v v ≠ 0 := by
    by_contra! hz
    exact hn (by simp [Frame.sum, series, hz])
  obtain ⟨v, hv⟩ := ex
  exact ⟨v, kernel_support hv⟩

variable {a b c d x y : ℤ}

/-- A nonvanishing symmetric sum with integral face half-perimeters forces
all four triangles to be admissible at level `k`. -/
theorem base_support (hn : (base k a b c d x y).sum k ≠ 0)
    (h₁ : Even (a+b+x)) (h₂ : Even (x+c+d)) (h₃ : Even (b+c+y)) (h₄ : Even (a+y+d)) :
    Tri k a b x ∧ Tri k x c d ∧ Tri k b c y ∧ Tri k a y d := by
  obtain ⟨v, hv⟩ := Frame.sum_support hn
  dsimp only [base] at hv
  obtain ⟨_, _⟩ := h₁
  obtain ⟨_, _⟩ := h₂
  obtain ⟨_, _⟩ := h₃
  obtain ⟨_, _⟩ := h₄
  unfold Tri
  omega

/-- The right intermediate label may be extended by zero beyond the alcove.
This includes both missing neighbors `−1` and `k+1`. -/
theorem base_sum_zero_of_y_outside (hy : y < 0 ∨ (k : ℤ) < y)
    (h₁ : Even (a+b+x)) (h₂ : Even (x+c+d)) (h₃ : Even (b+c+y)) (h₄ : Even (a+y+d)) :
    (base k a b c d x y).sum k = 0 := by
  by_contra hn
  have := (base_support hn h₁ h₂ h₃ h₄).2.2.1.bounds
  omega

/-- Restriction to finite weights converts series support into the four
`allows` hypotheses of the Racah matrix formula. -/
theorem base_allows {a b c d x y : Weight k}
    (hn : (base k a.val b.val c.val d.val x.val y.val).sum k ≠ 0)
    (h₁ : Even ((a.val : ℤ)+b.val+x.val)) (h₂ : Even ((x.val : ℤ)+c.val+d.val))
    (h₃ : Even ((b.val : ℤ)+c.val+y.val)) (h₄ : Even ((a.val : ℤ)+y.val+d.val)) :
    (channels k).allows a b x ∧ (channels k).allows x c d ∧
      (channels k).allows b c y ∧ (channels k).allows a y d := by
  obtain ⟨u, v, w, z⟩ := base_support hn h₁ h₂ h₃ h₄
  exact ⟨u.allows h₁, v.allows h₂, w.allows h₃, z.allows h₄⟩

end CatLib.SlTwo.Racah
