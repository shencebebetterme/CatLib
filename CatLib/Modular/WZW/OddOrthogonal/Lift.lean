/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:12:45 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Mirror
public import CatLib.Modular.WZW.OddOrthogonal.Content

/-! # Resolving the loops of the orthogonal vector graph by parity -/

@[expose] public section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram
variable {n : ℕ} {a b c d : YoungDiagram} {x y : ℕ × ℕ}
variable {u v : ℤ} {m k : ℕ}

structure Short (n : ℕ) (a : YoungDiagram) : Prop extends Fits n a where
  bound : a.colLen 0 ≤ n

def Move (n : ℕ) (a b : YoungDiagram) (u : ℤ) : Prop :=
  (∃ x, AddBox a b x ∧ u = content n x) ∨
  (∃ x, AddBox b a x ∧ u = -content n x) ∨
  a = b ∧ a.colLen 0 = n ∧ u = 0

def Across (n : ℕ) (a b : YoungDiagram) (u : ℤ) : Prop :=
  (∃ x, AddBox a b x ∧ u = content n x) ∨
  (∃ x, AddBox b a x ∧ u = -content n x)

theorem Across.symm (h : Across n a b u) : Across n b a (-u) := by
  rcases h with ⟨x,h,rfl⟩|⟨x,h,rfl⟩
  · exact .inr ⟨x,h,rfl⟩
  exact .inl ⟨x,h,by omega⟩

theorem Across.mirror (p : Across n a b u) (h : Mirror n a c) (v : Mirror n b d) :
    Across n c d u := by
  have aux {a b c d : YoungDiagram} {x} (h : Mirror n a c) (v : Mirror n b d)
      (p : AddBox a b x) : Across n c d (content n x) := by
    obtain ⟨i,j⟩ := x
    by_cases z : j = 0
    · subst j
      refine .inr ⟨_,h.first v p,?_⟩
      have e : a.colLen 0 = i := p.col.1
      have := h.height
      have f : b.colLen 0 = i+1 := p.col.2
      have := v.height
      simp only [content]
      omega
    exact .inl ⟨_,h.step v p z,rfl⟩
  rcases p with ⟨x,p,rfl⟩|⟨x,p,rfl⟩
  · exact aux h v p
  exact (aux v h p).symm

theorem Move.symm (h : Move n a b u) : Move n b a (-u) := by
  rcases h with ⟨x,h,rfl⟩|⟨x,h,rfl⟩|⟨rfl,q,rfl⟩
  · exact .inr (.inl ⟨x,h,rfl⟩)
  · exact .inl ⟨x,h,by omega⟩
  exact .inr (.inr ⟨rfl,q,by omega⟩)

structure Lift (n m : ℕ) (a b : YoungDiagram) : Prop where
  base : Short n a
  side : a = b ∨ Mirror n a b
  parity : b.card % 2 = m % 2

theorem Short.lift (ha : Short n a) (m : ℕ) : ∃ b, Lift n m a b := by
  by_cases e : a.card % 2 = m % 2
  · exact ⟨a,ha,.inl rfl,e⟩
  obtain ⟨b,h⟩ := Mirror.exists_of_cols ha.cols
  have := h.parity
  exact ⟨b,ha,.inr h,by omega⟩

namespace Lift

theorem unique (p : Lift n m a b) (q : Lift n k a c) (e : m % 2 = k % 2) : b = c := by
  have := p.parity
  have := q.parity
  rcases p.side with rfl|u <;> rcases q.side with rfl|v
  · rfl
  · have := v.parity; omega
  · have := u.parity; omega
  exact u.unique v

theorem label (p : Lift n m a c) (q : Lift n k b c) : a = b := by
  have := p.base.bound
  have := q.base.bound
  rcases p.side with rfl|u <;> rcases q.side with rfl|v
  · rfl
  · have := v.height; omega
  · have := u.height; omega
  exact u.symm.unique v.symm

theorem across (p : Lift n m a c) (q : Lift n k b d) (e : m % 2 ≠ k % 2)
    (h : Move n a b u) : Across n c d u := by
  have := p.parity
  have := q.parity
  rcases h with h|h|⟨rfl,f,rfl⟩
  · obtain ⟨x,r,rfl⟩ := h
    have := r.card
    rcases p.side with rfl|s <;> rcases q.side with rfl|t
    · exact .inl ⟨_,r,rfl⟩
    · have := t.parity; omega
    · have := s.parity; omega
    exact Across.mirror (.inl ⟨_,r,rfl⟩) s t
  · obtain ⟨x,r,rfl⟩ := h
    have := r.card
    rcases p.side with rfl|s <;> rcases q.side with rfl|t
    · exact .inr ⟨_,r,rfl⟩
    · have := t.parity; omega
    · have := s.parity; omega
    exact Across.mirror (.inr ⟨_,r,rfl⟩) s t
  rcases p.side with rfl|s <;> rcases q.side with rfl|t
  · omega
  · have := t.height
    exact .inl ⟨_,Mirror.column_step f (by omega) t.rest,by simp [content]⟩
  · have := s.height
    exact .inr ⟨_,Mirror.column_step f (by omega) s.rest,by simp [content]⟩
  have := s.parity
  have := t.parity
  omega

private theorem one_short (p : Short n a) (q : Short n b) (h : Mirror n b d)
    (v : Across n a d u) : Move n a b u := by
  have := p.bound
  have := q.bound
  have := h.height
  rcases v with ⟨⟨i,j⟩,r,rfl⟩|⟨x,r,rfl⟩
  · by_cases z : j = 0
    · subst j
      have f : a.colLen 0 = i := r.col.1
      have g : d.colLen 0 = i+1 := r.col.2
      have m : Mirror n a d := by
        refine ⟨by omega,?_⟩
        intro x e
        rw [r.mem,or_iff_right (show x ≠ (i,0) from fun t => e (congrArg Prod.snd t))]
      exact .inr (.inr ⟨m.symm.unique h.symm,by omega,by simp only [content]; omega⟩)
    have := r.other_col (j:=0) (Ne.symm z)
    omega
  have := cols_le r.le 0
  omega

theorem move (p : Lift n m a c) (q : Lift n k b d) (h : Across n c d u) :
    Move n a b u := by
  have same {u : ℤ} (e : Across n a b u) : Move n a b u := e.imp_right Or.inl
  rcases p.side with rfl|s <;> rcases q.side with rfl|t
  · exact same h
  · exact one_short p.base q.base t h
  · simpa using (one_short q.base p.base s h.symm).symm
  exact same (h.mirror s.symm t.symm)

end Lift

theorem Fits.fold (ha : Fits n a) (m : ℕ) (e : a.card % 2 = m % 2) :
    ∃ b, Lift n m b a := by
  by_cases f : a.colLen 0 ≤ n
  · exact ⟨a,⟨ha,f⟩,.inl rfl,e⟩
  obtain ⟨b,h⟩ := Mirror.exists_of_cols ha.cols
  have := h.height
  have le : b ≤ a := by
    rintro ⟨i,j⟩ p
    by_cases z : j = 0
    · subst j
      rw [mem_iff_lt_colLen] at p ⊢
      omega
    exact (h.rest _ z).mpr p
  exact ⟨b,⟨ha.mono le,by omega⟩,.inr h.symm,e⟩

end CatLib.WZW.OrthogonalDiagram
