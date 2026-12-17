/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:24:13 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungTableau

/-! # The two-tableau collision lemma

If no two entries of a column of the source land in one row of
the target, the source's sum of column numbers is strictly larger
unless the diagrams coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht.Tableau
open Equiv YoungDiagram
variable {n : ℕ} {p q : Nat.Partition n} (T : Tableau p) (U : Tableau q)

theorem col_count (j : ℕ) :
    (ofPartition p).colLen j = ∑ i, if T.col i = j then 1 else 0 := by
  rw [colLen_eq_card, YoungDiagram.col, ← T.cells, Finset.filter_image,
    Finset.card_image_of_injective _ T.cell_injective]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem eq_of_permutation (g : Perm (Fin n)) (h : ∀ i, T.col (g i) = U.col i) : p = q := by
  have eq (j : ℕ) : (ofPartition p).colLen j = (ofPartition q).colLen j := by
    rw [T.col_count j,U.col_count j,← Equiv.sum_comp g (fun i => if T.col i = j then (1 : ℕ) else 0)]
    simp only [h]
  apply equivPartition.symm.injective
  apply Subtype.ext
  change ofPartition p = ofPartition q
  exact SetLike.ext fun ⟨i,j⟩ => by rw [mem_iff_lt_colLen,eq j,mem_iff_lt_colLen]

theorem collision_of_ne (g : Perm (Fin n)) (ne : p ≠ q) (w : U.weight ≤ T.weight) :
    ¬ Function.Injective (T.intermediate U g) := by
  intro inj
  obtain ⟨c,hc⟩ := T.permutation U g inj w
  exact ne (T.eq_of_permutation U c fun i => (hc i).2)

private theorem preserving_swap {X Y : Type} [DecidableEq X] (l : X → Y) (u v : X) (e : l u = l v) :
    swap u v ∈ RectangularTableau.preserving l := by
  intro a
  rcases eq_or_ne a u with rfl | hu
  · rw [swap_apply_left,e]
  rcases eq_or_ne a v with rfl | hv
  · rw [swap_apply_right,e]
  rw [swap_apply_of_ne_of_ne hu hv]

/-- The colliding pair supplies a transposition in both stabilizers after conjugation. -/
theorem collision (g : Perm (Fin n)) (h : ¬ Function.Injective (T.intermediate U g)) :
    ∃ (r : T.rows) (c : U.columns), r.val * g = g * c.val ∧ Perm.sign c.val = -1 := by
  obtain ⟨x,y,hxy,ne⟩ := Function.not_injective_iff.mp h
  have row : T.row (g x) = T.row (g y) := (Prod.mk.inj hxy).1
  have col : U.col x = U.col y := (Prod.mk.inj hxy).2
  refine ⟨⟨_,preserving_swap _ _ _ row⟩,⟨_,preserving_swap _ _ _ col⟩,?_,Perm.sign_swap ne⟩
  exact eq_mul_inv_iff_mul_eq.mp (swap_apply_apply g x y)

end CatLib.Specht.Tableau
