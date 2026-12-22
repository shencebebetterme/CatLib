/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:09:09 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Diagram

/-! # Contents of adjacent orthogonal diagrams -/

@[expose] public section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram
variable {n : ℕ} {a b c d : YoungDiagram} {x y : ℕ × ℕ}

def content (n : ℕ) (x : ℕ × ℕ) : ℤ := (n : ℤ) + x.2 - x.1

theorem Fits.bound (h : Fits n a) (u : x ∈ a) : x.1 ≤ 2*n ∧ x.2 ≤ 2*n := by
  have f : x.1 < a.colLen x.2 := mem_iff_lt_colLen.mp u
  have g : x.2 < a.rowLen x.1 := mem_iff_lt_rowLen.mp u
  have := a.colLen_anti 0 x.2 (by omega)
  have := a.rowLen_anti 0 x.1 (by omega)
  have := h.cols
  have := h.rows
  omega

theorem short {t : ℤ} (a : -(4*(n : ℤ)) < t) (b : t < 4*(n : ℤ)) (e : t ≠ 0) :
    ¬ (4*(n : ℤ)) ∣ t := by
  intro d
  rcases lt_or_gt_of_ne e with h|h
  · obtain ⟨v,hv⟩ := d
    have := Int.le_of_dvd (show 0 < -t by omega)
      (show (4*(n : ℤ)) ∣ -t from ⟨-v,by rw [hv,Int.mul_neg]⟩)
    omega
  have := Int.le_of_dvd h d
  omega

namespace AddBox

private theorem corners (p : AddBox a b x) (q : AddBox a c y) (e : x ≠ y) :
    x.1 < y.1 ∧ y.2 < x.2 ∨ y.1 < x.1 ∧ x.2 < y.2 := by
  have f : ¬(x.1 ≤ y.1 ∧ x.2 ≤ y.2) := fun h =>
    p.fresh (q.minimal (lt_of_le_of_ne h e))
  have g : ¬(y.1 ≤ x.1 ∧ y.2 ≤ x.2) := fun h =>
    q.fresh (p.minimal (lt_of_le_of_ne h e.symm))
  omega

private theorem apart (_hn : 2 ≤ n) (p : AddBox a b x) (q : AddBox a c y)
    (hb : Fits n b) (hc : Fits n c) (i : x.1 < y.1) (j : y.2 < x.2) :
    2 ≤ content n x - content n y ∧ content n x - content n y < 4*(n : ℤ) := by
  unfold content
  have := hb.bound p.top
  have := hc.bound q.top
  by_cases e : 1 < y.1
  · have f : (1,0) ∈ a := q.minimal (lt_of_le_of_ne (show 1 ≤ y.1 ∧ 0 ≤ y.2 by omega) (fun h => e.ne (congrArg Prod.fst h)))
    by_cases z : x.1 = 0
    · have u : x.2+0 < 2*n := hb.pair p.top (p.le f) (by change x.1 ≠ 1; omega)
      omega
    omega
  omega

theorem separate_add (hn : 2 ≤ n) (p : AddBox a b x) (q : AddBox a c y)
    (hb : Fits n b) (hc : Fits n c) (e : x ≠ y) :
    ¬ (4*(n : ℤ)) ∣ content n x - content n y := by
  rcases corners p q e with ⟨i,j⟩|⟨i,j⟩
  · have := apart hn p q hb hc i j
    apply short <;> omega
  have := apart hn q p hc hb i j
  apply short <;> omega

theorem axial (p : AddBox b a x) (q : AddBox c a y) (ha : Fits n a) (e : x ≠ y) :
    (2 ≤ content n x - content n y ∨ content n x - content n y ≤ -2) ∧
    -(4*(n : ℤ)-1) < content n x - content n y ∧ content n x - content n y < 4*(n : ℤ)-1 := by
  have f : ¬(x.1 ≤ y.1 ∧ x.2 ≤ y.2) := fun h => e (p.maximal q.top h).symm
  have g : ¬(y.1 ≤ x.1 ∧ y.2 ≤ x.2) := fun h => e (q.maximal p.top h)
  have := ha.pair p.top q.top (by omega)
  have := ha.col_pair p.top q.top (by omega)
  unfold content
  omega

theorem separate_mixed (p : AddBox a b x) (q : AddBox c a y) (hb : Fits n b) :
    ¬ (4*(n : ℤ)) ∣ content n x + content n y := by
  by_cases i : x.1 = y.1
  · have e := p.row.1
    rw [i,q.row.2] at e
    unfold content
    rintro ⟨v,h⟩
    rw [mul_assoc] at h
    omega
  by_cases j : x.2 = y.2
  · have e := p.col.1
    rw [j,q.col.2] at e
    unfold content
    rintro ⟨v,h⟩
    rw [mul_assoc] at h
    omega
  have := hb.pair p.top (p.le q.top) i
  have := hb.col_pair p.top (p.le q.top) j
  unfold content
  apply short <;> omega

end AddBox
end CatLib.WZW.OrthogonalDiagram
