/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:39:03 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Total
public import CatLib.Models.WZW.Fields.VectorSector

/-! # Counting the vector sector of an orthogonal fusion chain -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

open Corner
variable {v : Weight t k} {γ : ℕ → Weight t k} {a : Weight t 1}

theorem unique_neighbour (x y z : L) (two : v.qdim = 2) (one : x.qdim = 1)
    (dim : y.qdim = 2) (charge : t.charge k v = v)
    (w : mult v y x ≠ 0) (u : mult v x z ≠ 0) : z = y := by
  have h : Hits v x {y} := by
    intro b p
    rw [mem_singleton.mp p,mult_reciprocity,charge]
    exact w
  rw [h.exact_row (by simp [mass,two,one,dim])] at u
  by_contra e
  simp [e] at u

/-- Index the dimension-one ends separately from the interior. An end
loop contributes the same label as the final interior vertex. -/
structure Spectrum (p : Chain v γ m) (b : ℕ) where
  points : Fin b ↪ L
  dim : ∀ i, (points i).qdim = 1
  distinct : ∀ i j, 1 ≤ i → i < j → j ≤ m → γ i ≠ γ j
  ends : ∀ x, x ∈ Set.range points → x ∈ p.block 0 ∨ x ∈ p.block (m+1)
  left : ∀ x ∈ p.block 0, x ∈ Set.range points
  right : ∀ x ∈ p.block (m+1), x ∈ Set.range points ∨ x = γ m

namespace Spectrum
variable {p : Chain v γ m} {b : ℕ} (s : Spectrum p b)

def rows : (Fin b ⊕ Fin m) ↪ L where
  toFun := Sum.elim s.points (fun j => γ (j.val+1))
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (s.points.injective e)
    · have h : (s.points i).qdim = (γ (j.val+1)).qdim := congrArg Weight.qdim e
      rw [s.dim,p.dimension _ (by omega) (by omega)] at h
      norm_num at h
    · have h : (s.points j).qdim = (γ (i.val+1)).qdim := congrArg Weight.qdim e.symm
      rw [s.dim,p.dimension _ (by omega) (by omega)] at h
      norm_num at h
    rcases lt_trichotomy i.val j.val with u|u|u
    · exact (s.distinct (i.val+1) (j.val+1) (by omega) (by omega) (by omega) e).elim
    · exact congrArg Sum.inr (Fin.ext u)
    exact (s.distinct (j.val+1) (i.val+1) (by omega) (by omega) (by omega) e.symm).elim

theorem gamma (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) : γ i ∈ Set.range s.rows :=
  ⟨.inr ⟨i-1,by omega⟩,congrArg γ (Nat.sub_add_cancel lo)⟩

theorem point {x : L} (h : x ∈ Set.range s.points) : x ∈ Set.range s.rows := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨.inl i,rfl⟩

theorem mem (i : ℕ) (hi : i ≤ m+1) (x : L) (u : x ∈ p.block i) : x ∈ Set.range s.rows := by
  by_cases l : i = 0
  · subst i
    exact s.point (s.left x u)
  by_cases r : i = m+1
  · subst i
    rcases s.right x u with e|e
    · exact s.point e
    exact e.symm ▸ s.gamma m p.pos le_rfl
  rw [p.inner _ (by omega) (by omega),mem_singleton] at u
  exact u.symm ▸ s.gamma i (by omega) (by omega)

theorem closed (charge : t.charge k v = v) (x y : L) (u : mult v x y ≠ 0)
    (h : x ∈ Set.range s.rows) : y ∈ Set.range s.rows := by
  obtain ⟨i,rfl⟩ := h
  cases i with
  | inl i =>
    change mult v (s.points i) y ≠ 0 at u
    rcases s.ends _ ⟨i,rfl⟩ with e|e
    · rw [unique_neighbour _ _ _ p.two (s.dim i) (p.dimension 1 le_rfl p.pos)
        charge (p.left 1 le_rfl p.pos _ e) u]
      exact s.gamma 1 le_rfl p.pos
    rw [unique_neighbour _ _ _ p.two (s.dim i) (p.dimension _ p.pos le_rfl)
      charge (p.right m p.pos le_rfl _ e) u]
    exact s.gamma m p.pos le_rfl
  | inr i =>
    change mult v (γ (i.val+1)) y ≠ 0 at u
    rw [p.row _ (by omega) (by omega),ite_ne_right_iff] at u
    rcases mem_union.mp u.1 with h|h
    · exact s.mem (i.val+1-1) (by omega) _ h
    exact s.mem (i.val+1+1) (by omega) _ h

theorem parity (g : VectorSector v a) (f : value a v = 1)
    (charge : t.charge k v = v) (unit : O ∈ p.block 0) (x : L) :
    value a x = 1 ↔ x ∈ Set.range s.rows := by
  refine ⟨g.reach _ (s.mem 0 (by omega) _ unit) (s.closed charge) x,?_⟩
  have e (i) (hi : i ≤ m+1) (y) (r : y ∈ p.block i) : value a y = 1 := by
    rw [p.phases g.integral i hi _ r,f,one_pow]
  rintro ⟨i,rfl⟩
  cases i with
  | inl i =>
    rcases s.ends _ ⟨i,rfl⟩ with u|u
    · exact e 0 (by omega) _ u
    exact e _ le_rfl _ u
  | inr i =>
    exact e (i.val+1) (by omega) (γ (i.val+1))
      (by simp [p.inner (i.val+1) (by omega) (by omega)])

include s in
theorem total (g : VectorSector v a) (f : value a v = 1)
    (charge : t.charge k v = v) (unit : O ∈ p.block 0) (ne : O ≠ along a k)
    (sign : ∀ x : L, value a x = 1 ∨ value a x = -1) :
    fusionGlobalFPDim (C := W t k) ℂ = 2 * (b + 4 * (m : ℝ)) := by
  rw [total_of_parity s.rows g.integral ne sign (s.parity g f charge unit),Fintype.sum_sum_type]
  have l (i : Fin b) : (s.rows (.inl i)).qdim = 1 := s.dim i
  have r (i : Fin m) : (s.rows (.inr i)).qdim = 2 := p.dimension (i.val+1) (by omega) (by omega)
  simp [l,r]
  ring

end Spectrum
end CatLib.WZW.Metaplectic
