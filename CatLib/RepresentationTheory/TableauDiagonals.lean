/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:39 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularTableau
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-! # Independent diagonal permutations of a square tableau

A permutation preserving the sum of the two coordinates cannot factor as
a column permutation followed by a row permutation unless it is the identity.
The proof sums the squares of the row displacements. A square of side `2m`
contains `m` disjoint such diagonals with at least `m` boxes apiece.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open Equiv
variable {m n : ℕ}

/-- The diagonal through a box, numbered by the sum of its coordinates. -/
def diagonal (x : Box m n) : ℕ := x.1.val + x.2.val

/-- The intermediate array of a nontrivial diagonal permutation has a collision. -/
theorem diagonal_collision {g : Perm (Box m n)} (hg : g ∈ preserving diagonal)
    (hne : g ≠ 1) : ¬ Function.Injective (intermediate g) := by
  intro hj
  let f := Equiv.ofBijective (intermediate g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hj,rfl⟩)
  let r (x : Box m n) : ℤ := x.1.val
  let c (x : Box m n) : ℤ := x.2.val
  have d (x) : r (g x) + c (g x) = r x + c x := by
    have e := hg x
    unfold diagonal at e
    dsimp [r,c]
    omega
  have pair : ∑ x, r (g x) * c x = ∑ x, r x * c x :=
    Equiv.sum_comp f (fun x => r x * c x)
  have sq : ∑ x, r (g x) ^ 2 = ∑ x, r x ^ 2 := Equiv.sum_comp g (fun x => r x ^ 2)
  have pair' : ∑ x, r (g x) * c (g x) = ∑ x, r x * c x :=
    Equiv.sum_comp g (fun x => r x * c x)
  have zero : ∑ x, (r (g x) - r x) ^ 2 = 0 := by
    have eq (x) : (r (g x) - r x) ^ 2 =
        r x ^ 2 - r (g x) ^ 2 + 2 * (r (g x) * c x - r (g x) * c (g x)) := by
      rw [show c (g x) = r x + c x - r (g x) from by have := d x; omega]
      ring
    simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sq,
      pair, pair', sub_self, mul_zero, add_zero]
  apply hne
  apply Perm.ext
  intro x
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp zero x
    (Finset.mem_univ x)
  have hr := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  have hc : c (g x) = c x := by have := d x; omega
  change g x = x
  dsimp [r,c] at hr hc
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Select `m` consecutive cells on each of `m` diagonals. -/
def selected (m : ℕ) : Box m m ↪ Box (2*m) (2*m) where
  toFun x := (⟨x.2.val,by omega⟩, ⟨m + x.1.val - x.2.val,by omega⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun x => x.1.val) h
    have h₂ := congrArg (fun x => x.2.val) h
    dsimp at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h₁)

theorem selected_diagonal (x : Box m m) : diagonal (selected m x) = m + x.1.val := by
  change x.2.val + (m + x.1.val - x.2.val) = _
  omega

/-- Independently permute the selected cells of each diagonal. -/
def onStrips (p : Fin m → Perm (Fin m)) : Perm (Box m m) where
  toFun x := (x.1, p x.1 x.2)
  invFun x := (x.1, (p x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

open Classical in
/-- Extend a family of diagonal permutations by the identity elsewhere. -/
def diagonalPerm (p : Fin m → Perm (Fin m)) : Perm (Box (2*m) (2*m)) :=
  (onStrips p).extendDomain (selected m).toEquivRange

theorem diagonalPerm_selected (p : Fin m → Perm (Fin m)) (x : Box m m) :
    diagonalPerm p (selected m x) = selected m (onStrips p x) :=
  Perm.extendDomain_apply_image _ _ _

theorem diagonalPerm_injective :
    Function.Injective (diagonalPerm (m := m)) := by
  intro p q h
  funext i
  apply Perm.ext
  intro j
  have e := diagonalPerm_selected p (i,j)
  rw [h, diagonalPerm_selected] at e
  exact congrArg Prod.snd ((selected m).injective e.symm)

theorem diagonalPerm_mem (p : Fin m → Perm (Fin m)) :
    diagonalPerm p ∈ preserving diagonal := by
  intro x
  by_cases hx : x ∈ Set.range (selected m)
  · obtain ⟨a,rfl⟩ := hx
    rw [diagonalPerm_selected, selected_diagonal, selected_diagonal]
    rfl
  · unfold diagonalPerm
    rw [Perm.extendDomain_apply_not_subtype _ _ hx]

end CatLib.RectangularTableau
