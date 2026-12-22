/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:13:41 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Lift

/-! # The exceptional lift at the long end of the first row -/

@[expose] public section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram
variable {n : ℕ} {a b c d : YoungDiagram} {x y : ℕ × ℕ}
variable {u v : ℤ} {m k : ℕ}

theorem Mirror.row_bound (h : Mirror n a b) (i : ℕ) : b.rowLen i ≤ max (a.rowLen i) 1 := by
  by_contra! f
  let j := max (a.rowLen i) 1
  have e : (i,j) ∈ b := mem_iff_lt_rowLen.mpr f
  have v := mem_iff_lt_rowLen.mp ((h.rest (i,j) (by change j ≠ 0; unfold j; omega)).mpr e)
  unfold j at v
  omega

theorem Lift.fits (p : Lift n m a b) (hn : 2 ≤ n) (e : a.rowLen 0 ≠ 2*n+1) : Fits n b := by
  rcases p.side with rfl|h
  · exact p.base.toFits
  constructor
  · have := h.row_bound 0
    have := h.row_bound 1
    have := p.base.rows
    have := a.rowLen_anti 0 1 (by decide)
    omega
  have := h.height
  have := h.column (j:=1) (by decide)
  have := a.colLen_anti 0 1 (by decide)
  omega

theorem Short.leaf (ha : Short n a) (hn : 2 ≤ n) (e : a.rowLen 0 = 2*n+1)
    (hb : Short n b) (p : Move n b a u) : AddBox b a (0,2*n) := by
  have := ha.rows
  have r (i : ℕ) (h : i ≠ 0) : a.rowLen i = 0 := by
    have := a.rowLen_anti 1 i (by omega)
    omega
  rcases p with ⟨⟨i,j⟩,p,_⟩|⟨⟨i,j⟩,p,_⟩|⟨rfl,p,_⟩
  · have f : a.rowLen i = j+1 := p.row.2
    have g : i = 0 := by by_contra h; have := r i h; omega
    subst i
    rwa [show 2*n = j by omega]
  · have := hb.rows
    have := rows_le p.le 0
    have f : b.rowLen i = j+1 := p.row.2
    have g : a.rowLen i = j := p.row.1
    by_cases z : i = 0
    · subst i; omega
    have := b.rowLen_anti 1 i (by omega)
    omega
  have h : (1,0) ∈ b := mem_iff_lt_colLen.mpr (by omega)
  have := mem_iff_lt_rowLen.mp h
  omega

theorem Lift.fits_of_pair (h : Lift n m a d) (hn : 2 ≤ n)
    (hb : Short n b) (hc : Short n c) (p : Move n b a u) (q : Move n c a v) (ne : b ≠ c) :
    Fits n d :=
  h.fits hn fun e => ne ((h.base.leaf hn e hb p).source (h.base.leaf hn e hc q))

theorem Lift.previous (p : Lift n m a b) (hn : 2 ≤ n) (e : 0 < b.card) :
    ∃ c d x, Lift n (b.card-1) c d ∧ AddBox d b x := by
  by_cases f : Fits n b
  · obtain ⟨d,x,r⟩ := predecessor e
    have := r.card
    obtain ⟨c,h⟩ := (f.mono r.le).fold (b.card-1) (by omega)
    exact ⟨c,d,x,h,r⟩
  have row : a.rowLen 0 = 2*n+1 := Classical.byContradiction fun g => f (p.fits hn g)
  have ha : 0 < a.card := by
    apply Finset.card_pos.mpr
    exact ⟨(0,0),mem_iff_lt_rowLen.mpr (by omega)⟩
  obtain ⟨c,x,r⟩ := predecessor ha
  have hc : Short n c := ⟨p.base.toFits.mono r.le,(cols_le r.le 0).trans p.base.bound⟩
  have g := p.base.leaf hn row hc (u:=content n x) (.inl ⟨x,r,rfl⟩)
  rcases p.side with rfl|v
  · exact False.elim (f p.base.toFits)
  obtain ⟨d,h⟩ := Mirror.exists_of_cols hc.cols
  have j := h.step v g (by change 2*n ≠ 0; omega)
  have := j.card
  exact ⟨c,d,_,⟨hc,.inr h,by omega⟩,j⟩

theorem Short.nonzero (h : Short n b) (p : AddBox a b x) :
    0 < content n x ∧ content n x < 4*(n : ℤ) := by
  have := h.bound
  have f : x.1 < b.colLen 0 := mem_iff_lt_colLen.mp
    (b.up_left_mem (le_refl x.1) (Nat.zero_le x.2) p.top)
  have := h.toFits.bound p.top
  unfold content
  omega

theorem Move.separate (hn : 2 ≤ n) (ha : Short n a) (hb : Short n b) (hc : Short n c)
    (p : Move n a b u) (q : Move n a c v) (e : (4*(n : ℤ)) ∣ u - v) : b = c := by
  rcases p with ⟨x,p,rfl⟩|⟨x,p,rfl⟩|⟨rfl,_,rfl⟩ <;>
    rcases q with ⟨y,q,rfl⟩|⟨y,q,rfl⟩|⟨rfl,_,rfl⟩
  · by_cases z : x = y
    · subst y; exact p.target q
    exact False.elim (p.separate_add hn q hb.toFits hc.toFits z e)
  · rw [sub_neg_eq_add] at e
    exact False.elim (p.separate_mixed q hb.toFits e)
  · have := hb.nonzero p
    exact False.elim (short (n:=n) (by omega) (by omega) (by omega) e)
  · apply False.elim
    apply q.separate_mixed p hc.toFits
    obtain ⟨w,hw⟩ := e
    exact ⟨-w,by rw [Int.mul_neg,← hw]; omega⟩
  · by_cases z : x = y
    · subst y; exact p.source q
    have := q.axial p ha.toFits (Ne.symm z)
    exact False.elim (short (n:=n) (by omega) (by omega) (by omega) e)
  · have := ha.nonzero p
    exact False.elim (short (n:=n) (by omega) (by omega) (by omega) e)
  · have := hc.nonzero q
    exact False.elim (short (n:=n) (by omega) (by omega) (by omega) e)
  · have := ha.nonzero q
    exact False.elim (short (n:=n) (by omega) (by omega) (by omega) e)
  rfl

end CatLib.WZW.OrthogonalDiagram
