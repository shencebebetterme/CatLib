/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:11:13 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Diagram

/-! # The two first columns of an orthogonal label -/

@[expose] public section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram
variable {n : ℕ} {a b c d : YoungDiagram} {x y : ℕ × ℕ}

/-- The determinant changes only the first column. -/
structure Mirror (n : ℕ) (a b : YoungDiagram) : Prop where
  height : a.colLen 0 + b.colLen 0 = 2*n+1
  rest : ∀ x : ℕ × ℕ, x.2 ≠ 0 → (x ∈ a ↔ x ∈ b)

theorem col_eq {j m : ℕ} (h : ∀ i, (i,j) ∈ a ↔ i < m) : a.colLen j = m := by
  simp only [mem_iff_lt_colLen] at h
  have := h m
  have := h (a.colLen j)
  omega

theorem row_eq {i m : ℕ} (h : ∀ j, (i,j) ∈ a ↔ j < m) : a.rowLen i = m := by
  simp only [mem_iff_lt_rowLen] at h
  have := h m
  have := h (a.rowLen i)
  omega

theorem AddBox.other_col (h : AddBox a b x) {j : ℕ} (e : j ≠ x.2) :
    b.colLen j = a.colLen j := by
  apply col_eq
  intro i
  rw [h.mem,or_iff_right (show (i,j) ≠ x from fun u => e (congrArg Prod.snd u)),mem_iff_lt_colLen]

theorem AddBox.other_row (h : AddBox a b x) {i : ℕ} (e : i ≠ x.1) :
    b.rowLen i = a.rowLen i := by
  apply row_eq
  intro j
  rw [h.mem,or_iff_right (show (i,j) ≠ x from fun u => e (congrArg Prod.fst u)),mem_iff_lt_rowLen]

namespace Mirror

theorem symm (h : Mirror n a b) : Mirror n b a :=
  ⟨(Nat.add_comm _ _).trans h.height,fun x e => (h.rest x e).symm⟩

theorem unique (h : Mirror n a b) (v : Mirror n a c) : b = c := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  by_cases e : j = 0
  · subst j
    rw [mem_iff_lt_colLen,mem_iff_lt_colLen]
    have := h.height
    have := v.height
    omega
  exact (h.rest _ e).symm.trans (v.rest _ e)

theorem exists_of_cols (e : a.colLen 0 + a.colLen 1 ≤ 2*n+1) : ∃ b, Mirror n a b := by
  let m := 2*n+1-a.colLen 0
  let s := (a.cells.filter (fun x => x.2 ≠ 0)) ∪ (Finset.range m ×ˢ {0})
  have test (i j : ℕ) : (i,j) ∈ s ↔ (j ≠ 0 ∧ (i,j) ∈ a) ∨ j = 0 ∧ i < m := by
    simp [s,and_comm,eq_comm]
  let b : YoungDiagram := ⟨s,by
    rintro ⟨i,j⟩ ⟨u,v⟩ ⟨hi,hj⟩ h
    change u ≤ i at hi
    change v ≤ j at hj
    apply (test u v).mpr
    rcases (test i j).mp h with ⟨ne,h⟩|⟨rfl,h⟩
    · by_cases z : v = 0
      · have f := mem_iff_lt_colLen.mp (a.up_left_mem (le_refl i) (show 1 ≤ j by omega) h)
        exact .inr ⟨z,by unfold m; omega⟩
      exact .inl ⟨z,a.up_left_mem hi hj h⟩
    exact .inr ⟨by omega,by omega⟩⟩
  refine ⟨b,?_,?_⟩
  · have t : b.colLen 0 = m := col_eq fun i => by simpa using (show (i,0) ∈ b ↔ _ from test i 0)
    unfold m at t
    omega
  rintro ⟨i,j⟩ (e : j ≠ 0)
  simpa [e] using (show (i,j) ∈ b ↔ _ from test i j).symm

theorem column (h : Mirror n a b) {j : ℕ} (e : j ≠ 0) : a.colLen j = b.colLen j :=
  col_eq fun i => (h.rest (i,j) e).trans mem_iff_lt_colLen

theorem size (h : Mirror n a b) : a.card + b.colLen 0 = b.card + a.colLen 0 := by
  have s : a.cells.filter (fun x => x.2 ≠ 0) = b.cells.filter (fun x => x.2 ≠ 0) := by
    ext x
    simp only [Finset.mem_filter,mem_cells]
    by_cases e : x.2 = 0
    · simp [e]
    rw [h.rest _ e]
  have count (c : YoungDiagram) :
      c.colLen 0 + (c.cells.filter (fun x => x.2 ≠ 0)).card = c.card := by
    rw [colLen_eq_card]
    exact Finset.card_filter_add_card_filter_not (s := c.cells) (fun x => x.2 = 0)
  have := count a
  rw [s] at this
  have := count b
  omega

theorem parity (h : Mirror n a b) : a.card % 2 ≠ b.card % 2 := by
  have := h.height
  have := h.size
  omega

theorem step (h : Mirror n a c) (v : Mirror n b d) (p : AddBox a b x) (e : x.2 ≠ 0) :
    AddBox c d x := by
  refine ⟨fun t => p.fresh ((h.rest _ e).mpr t),?_⟩
  ext y
  simp only [Finset.mem_insert,mem_cells]
  by_cases z : y.2 = 0
  · have ne : y ≠ x := fun q => e (q ▸ z)
    rw [or_iff_right ne,← Prod.eta y,mem_iff_lt_colLen,mem_iff_lt_colLen,z]
    have := p.other_col (Ne.symm e)
    have := h.height
    have := v.height
    omega
  rw [← v.rest _ z,← h.rest _ z,p.mem]

theorem column_step {i : ℕ} (e : a.colLen 0 = i) (f : b.colLen 0 = i+1)
    (v : ∀ x : ℕ × ℕ, x.2 ≠ 0 → (x ∈ a ↔ x ∈ b)) : AddBox a b (i,0) := by
  refine ⟨by simp [mem_iff_lt_colLen,e],?_⟩
  ext ⟨u,j⟩
  simp only [Finset.mem_insert,mem_cells]
  by_cases z : j = 0
  · subst j
    simp only [mem_iff_lt_colLen,f,e,Prod.mk.injEq,and_true]
    omega
  rw [or_iff_right (show (u,j) ≠ (i,0) from fun t => z (congrArg Prod.snd t)),v _ z]

theorem first (h : Mirror n a c) (v : Mirror n b d) {i : ℕ} (p : AddBox a b (i,0)) :
    AddBox d c (2*n-i,0) := by
  have := p.col
  have := h.height
  have := v.height
  apply column_step (by dsimp at *; omega) (by dsimp at *; omega)
  intro y e
  rw [← v.rest _ e,← h.rest _ e,p.mem,
    or_iff_right (show y ≠ (i,0) from fun t => e (congrArg Prod.snd t))]

end Mirror

end CatLib.WZW.OrthogonalDiagram
