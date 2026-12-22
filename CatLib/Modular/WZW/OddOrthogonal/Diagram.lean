/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:08:00 +08:00
-/
module

public import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Max

/-! # Paths of orthogonal Young diagrams

The bounds on pairs of rows and columns are symmetric at level 2n+1.
We retain the entire first column so that the zero-weight step of the
vector representation is also an ordinary box move.
-/

@[expose] public section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram
variable {n : ℕ} {a b c d : YoungDiagram} {x y : ℕ × ℕ}

/-- The orthogonal alcove with the two determinant lifts kept separate. -/
structure Fits (n : ℕ) (a : YoungDiagram) : Prop where
  rows : a.rowLen 0 + a.rowLen 1 ≤ 2*n+1
  cols : a.colLen 0 + a.colLen 1 ≤ 2*n+1

theorem rows_le (h : a ≤ b) (i : ℕ) : a.rowLen i ≤ b.rowLen i := by
  by_contra! e
  exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr e)))

theorem cols_le (h : a ≤ b) (j : ℕ) : a.colLen j ≤ b.colLen j := by
  by_contra! e
  exact (lt_irrefl _) (mem_iff_lt_colLen.mp (h (mem_iff_lt_colLen.mpr e)))

theorem Fits.mono (h : Fits n b) (le : a ≤ b) : Fits n a :=
  ⟨(Nat.add_le_add (rows_le le _) (rows_le le _)).trans h.rows,
    (Nat.add_le_add (cols_le le _) (cols_le le _)).trans h.cols⟩

theorem Fits.transpose (h : Fits n a) : Fits n a.transpose := by
  constructor
  · simpa using h.cols
  simpa using h.rows

theorem Fits.pair (h : Fits n a) (u : x ∈ a) (v : y ∈ a) (e : x.1 ≠ y.1) :
    x.2 + y.2 < 2*n := by
  have f : x.2 < a.rowLen x.1 := mem_iff_lt_rowLen.mp u
  have g : y.2 < a.rowLen y.1 := mem_iff_lt_rowLen.mp v
  have b := h.rows
  by_cases z : x.1 = 0
  · rw [z] at f
    have := a.rowLen_anti 1 y.1 (by omega)
    omega
  have := a.rowLen_anti 1 x.1 (by omega)
  have := a.rowLen_anti 0 y.1 (by omega)
  omega

theorem Fits.col_pair (h : Fits n a) (u : x ∈ a) (v : y ∈ a) (e : x.2 ≠ y.2) :
    x.1 + y.1 < 2*n :=
  h.transpose.pair (x:=x.swap) (y:=y.swap) (mem_transpose.mpr u) (mem_transpose.mpr v) e

structure AddBox (a b : YoungDiagram) (x : ℕ × ℕ) : Prop where
  fresh : x ∉ a
  cells : b.cells = insert x a.cells

namespace AddBox

theorem mem (h : AddBox a b x) : y ∈ b ↔ y = x ∨ y ∈ a := by
  rw [← mem_cells,h.cells,Finset.mem_insert,mem_cells]

theorem top (h : AddBox a b x) : x ∈ b := h.mem.mpr (.inl rfl)
theorem le (h : AddBox a b x) : a ≤ b := fun _ u => h.mem.mpr (.inr u)

theorem card (h : AddBox a b x) : b.card = a.card+1 := by
  change b.cells.card = a.cells.card+1
  rw [h.cells,Finset.card_insert_of_notMem h.fresh]

theorem maximal (h : AddBox a b x) (u : y ∈ b) (e : x ≤ y) : y = x :=
  (h.mem.mp u).resolve_right fun v => h.fresh (a.isLowerSet e v)

theorem minimal (h : AddBox a b x) (e : y < x) : y ∈ a :=
  (h.mem.mp (b.isLowerSet e.le h.top)).resolve_left e.ne

theorem row (h : AddBox a b x) : a.rowLen x.1 = x.2 ∧ b.rowLen x.1 = x.2+1 := by
  have lo : x.2 < b.rowLen x.1 := mem_iff_lt_rowLen.mp h.top
  have hi : ¬ x.2 < a.rowLen x.1 := fun e => h.fresh (mem_iff_lt_rowLen.mpr e)
  have f (i : ℕ) (e : i < b.rowLen x.1) : i = x.2 ∨ i < a.rowLen x.1 := by
    rcases h.mem.mp (mem_iff_lt_rowLen.mpr e) with h|h
    · exact .inl (congrArg Prod.snd h)
    exact .inr (mem_iff_lt_rowLen.mp h)
  have := f (a.rowLen x.1) (by omega)
  by_cases v : x.2+1 < b.rowLen x.1
  · have := f _ v; omega
  omega

theorem transpose (h : AddBox a b x) : AddBox a.transpose b.transpose x.swap := by
  refine ⟨by simpa using h.fresh,?_⟩
  ext y
  simp only [mem_cells,mem_transpose,h.mem,Finset.mem_insert]
  exact or_congr (⟨fun e => by rw [← e,Prod.swap_swap],fun e => by rw [e,Prod.swap_swap]⟩ :
    y.swap = x ↔ y = x.swap) Iff.rfl

theorem col (h : AddBox a b x) : a.colLen x.2 = x.1 ∧ b.colLen x.2 = x.1+1 := by
  simpa using h.transpose.row

theorem source (h : AddBox a c x) (v : AddBox b c x) : a = b := by
  apply SetLike.ext
  intro z
  by_cases e : z = x
  · subst z; simp [h.fresh,v.fresh]
  exact ⟨fun u => (v.mem.mp (h.le u)).resolve_left e,fun u => (h.mem.mp (v.le u)).resolve_left e⟩

theorem target (h : AddBox a b x) (v : AddBox a c x) : b = c :=
  YoungDiagram.ext (h.cells.trans v.cells.symm)

theorem meet (h : AddBox b d x) (v : AddBox c d y) (ne : x ≠ y) : AddBox (b ⊓ c) b y := by
  refine ⟨fun e => v.fresh (mem_inf.mp e).2,?_⟩
  ext z
  simp only [mem_cells,Finset.mem_insert,mem_inf]
  have u : y ∈ b := (h.mem.mp v.top).resolve_left ne.symm
  by_cases e : z = y
  · subst z; simp [u]
  exact ⟨fun t => .inr ⟨t,(v.mem.mp (h.le t)).resolve_left e⟩,fun t => (t.resolve_left e).1⟩

theorem diamond (h : AddBox b d x) (v : AddBox c d y)
    {u w : ℕ × ℕ} (r : AddBox (b ⊓ c) a u) (s : AddBox a d w) : a = b ∨ a = c := by
  by_cases e : w = x
  · subst w; exact .inl (s.source h)
  by_cases f : w = y
  · subst w; exact .inr (s.source v)
  exact False.elim (s.fresh (r.le (mem_inf.mpr
    ⟨(h.mem.mp s.top).resolve_left e,(v.mem.mp s.top).resolve_left f⟩)))

end AddBox

theorem predecessor (e : 0 < a.card) : ∃ b x, AddBox b a x := by
  obtain ⟨x,h,m⟩ := a.cells.exists_max_image (fun p => p.1+p.2) (Finset.card_pos.mp e)
  let b : YoungDiagram := ⟨a.cells.erase x,by
    intro y z le v
    obtain ⟨ne,u⟩ := Finset.mem_erase.mp v
    refine Finset.mem_erase.mpr ⟨?_,a.isLowerSet le u⟩
    rintro rfl
    apply ne
    have t : y.1+y.2 ≤ z.1+z.2 := m y u
    exact Prod.ext (by have := le.1; have := le.2; omega) (by have := le.1; have := le.2; omega)⟩
  exact ⟨b,x,Finset.notMem_erase _ _,(Finset.insert_erase h).symm⟩

end CatLib.WZW.OrthogonalDiagram
