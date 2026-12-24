/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:38:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.BlockCrossing

/-! # Naturality of block crossings

Pass a single adjacent crossing through a row or column using the Artin
relations. Then pass an arbitrary braid through the whole rectangle.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n i a b k : ℕ}

private theorem row_slide (h : i+a < n) (hk : k+1 < a) :
    row n i a * adjacent n (i+k+1) = adjacent n (i+k) * row n i a := by
  induction k generalizing a i with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, a = d+2 := ⟨a-2, by omega⟩
    have far : Commute (row n (i+2) d) (adjacent n i) := by
      rw [← block_one_right]
      symm
      exact commute_block fun j hj _ => adjacent_far _ _ _ (by omega)
    simp only [Nat.add_zero]
    rw [row, row, mul_assoc, mul_assoc, ← mul_assoc (adjacent n (i+1)),
      ← adjacent_braid n i (by omega), ← mul_assoc, ← mul_assoc, far.eq]
    simp only [mul_assoc]
  | succ k ih =>
    obtain ⟨d, rfl⟩ : ∃ d, a = d+1 := ⟨a-1, by omega⟩
    rw [row, mul_assoc, (adjacent_far n i _ (by omega : i+1 < i+k.succ+1)).eq,
      ← mul_assoc, show i+k.succ = i+1+k by omega, ih (by omega) (by omega), mul_assoc]

private theorem column_slide (h : i+b < n) (hk : k+1 < b) :
    block n i 1 b * adjacent n (i+k) = adjacent n (i+k+1) * block n i 1 b := by
  induction k generalizing b i with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, b = d+2 := ⟨b-2, by omega⟩
    have far : Commute (block n (i+2) 1 d) (adjacent n i) := by
      symm
      exact commute_block fun j hj _ => adjacent_far _ _ _ (by omega)
    simp only [Nat.add_zero]
    rw [block_one_left, block_one_left, mul_assoc, mul_assoc, far.eq,
      ← mul_assoc (adjacent n (i+1)), ← mul_assoc, ← mul_assoc,
      adjacent_braid n i (by omega)]
    simp only [mul_assoc]
  | succ k ih =>
    obtain ⟨d, rfl⟩ : ∃ d, b = d+1 := ⟨b-1, by omega⟩
    rw [block_one_left, mul_assoc, show i+k.succ = i+1+k by omega,
      ih (by omega) (by omega), ← mul_assoc, (adjacent_far n i _ (by omega : i+1 < i+1+k+1)).eq,
      mul_assoc]

theorem block_left_generator (h : i+a+b ≤ n) (hk : k+1 < a) :
    block n i a b * adjacent n (i+b+k) = adjacent n (i+k) * block n i a b := by
  induction b generalizing i with
  | zero => simp
  | succ b ih =>
    rw [block, show i+(b+1) = i+1+b by omega, mul_assoc, ih (by omega),
      ← mul_assoc, show i+1+k = i+k+1 by omega, row_slide (by omega) hk, mul_assoc]

theorem block_right_generator (h : i+a+b ≤ n) (hk : k+1 < b) :
    block n i a b * adjacent n (i+k) = adjacent n (i+a+k) * block n i a b := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [block_add_left n i a 1, mul_assoc, column_slide (by omega) hk,
      ← mul_assoc, show i+k+1 = i+1+k by omega, ih (by omega), show i+1+a = i+(a+1) by omega,
      mul_assoc]

private theorem intertwine {g : GroupOn n} {f t : GroupOn a →* GroupOn n}
    (h : ∀ j, g * f (generator a j) = t (generator a j) * g) (x : GroupOn a) :
    g * f x = t x * g := by
  have e : (MulAut.conj g).toMonoidHom.comp f = t := by
    apply PresentedGroup.ext
    intro j
    exact (congrArg (· * g⁻¹) (h j)).trans (mul_inv_cancel_right _ _)
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e x)

/-- Naturality in both blocks at once. -/
theorem block_natural (h : i+a+b ≤ n) (x : GroupOn a) (y : GroupOn b) :
    block n i a b * (insert n (i+b) a x * insert n i b y) =
      (insert n (i+a) b y * insert n i a x) * block n i a b := by
  have e : block n i a b * insert n (i+b) a x = insert n i a x * block n i a b := by
    refine intertwine (fun j => ?_) x
    rw [insert_generator (by omega), insert_generator (by omega), block_left_generator h (by omega)]
  have f : block n i a b * insert n i b y = insert n (i+a) b y * block n i a b := by
    refine intertwine (fun j => ?_) y
    rw [insert_generator (by omega), insert_generator (by omega), block_right_generator h (by omega)]
  rw [← mul_assoc, e, mul_assoc, f, ← mul_assoc,
    (insert_commute le_rfl h x y).eq]

end CatLib.ArtinBraid
