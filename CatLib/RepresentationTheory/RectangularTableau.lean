/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:04:32 +08:00
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.EquivFin

/-! # Row and column groups of a rectangular Young tableau

For a permutation of a rectangle, either a pair in one column lands
in one row, or the permutation factors as a column permutation followed
by a row permutation. This is the rectangular case of the Young
symmetrizer lemma.
-/

@[expose] public section
namespace CatLib.RectangularTableau
open Equiv

variable {α β : Type*}

/-- The subgroup of permutations preserving a label. -/
def preserving (l : α → β) : Subgroup (Perm α) where
  carrier := {g | ∀ x, l (g x) = l x}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  inv_mem' {a} ha x := by simpa using (ha (a⁻¹ x)).symm

/-- An array with `m` rows and `n` columns. -/
abbrev Box (m n : ℕ) := Fin m × Fin n

/-- Permutations independently rearranging the cells of each row. -/
abbrev rows (m n : ℕ) := preserving (Prod.fst : Box m n → Fin m)

/-- Permutations independently rearranging the cells of each column. -/
abbrev columns (m n : ℕ) := preserving (Prod.snd : Box m n → Fin n)

variable {m n : ℕ} (g : Perm (Box m n))

theorem unique_product (c : columns m n) (r : rows m n) :
    c.val * r.val = 1 ↔ c = 1 ∧ r = 1 := by
  constructor
  · intro h
    have e : c.val = r.val⁻¹ := eq_inv_of_mul_eq_one_left h
    have h' : c.val ∈ rows m n := e ▸ (rows m n).inv_mem r.property
    have i : c.val = 1 := Perm.ext fun x => Prod.ext (h' x) (c.property x)
    rw [i, one_mul] at h
    exact ⟨Subtype.ext i, Subtype.ext h⟩
  · rintro ⟨rfl,rfl⟩
    exact one_mul _

/-- Place the image-row label and the original column label in each cell. -/
def intermediate (x : Box m n) : Box m n := ((g x).1, x.2)

/-- If each column has distinct image-row labels, the intermediate array
defines the required column permutation. -/
theorem factor (h : Function.Injective (intermediate g)) :
    ∃ (r : rows m n) (c : columns m n), g = r.val * c.val := by
  let c := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,rfl⟩)
  have hr : g * c⁻¹ ∈ rows m n := by
    intro x
    obtain ⟨y,rfl⟩ := c.surjective x
    change (g (c.symm (c y))).1 = (c y).1
    rw [c.symm_apply_apply]
    rfl
  exact ⟨⟨_,hr⟩, ⟨c, fun _ => rfl⟩, (inv_mul_cancel_right g c).symm⟩

/-- A collision supplies a column transposition that is also a row
transposition after conjugation. -/
theorem collision (h : ¬ Function.Injective (intermediate g)) :
    ∃ (r : rows m n) (c : columns m n), r.val * g = g * c.val ∧
      Perm.sign c.val = -1 := by
  obtain ⟨x,y,hxy,ne⟩ := Function.not_injective_iff.mp h
  have row : (g x).1 = (g y).1 := (Prod.mk.inj hxy).1
  have col : x.2 = y.2 := (Prod.mk.inj hxy).2
  have hs {X Y : Type} [DecidableEq X] (l : X → Y) (u v : X) (e : l u = l v) :
      swap u v ∈ preserving l := by
    intro a
    rcases eq_or_ne a u with rfl | hu
    · rw [swap_apply_left, e]
    rcases eq_or_ne a v with rfl | hv
    · rw [swap_apply_right, e]
    rw [swap_apply_of_ne_of_ne hu hv]
  refine ⟨⟨_,hs Prod.fst (g x) (g y) row⟩, ⟨_,hs Prod.snd x y col⟩, ?_, Perm.sign_swap ne⟩
  exact eq_mul_inv_iff_mul_eq.mp (swap_apply_apply g x y)

end CatLib.RectangularTableau
