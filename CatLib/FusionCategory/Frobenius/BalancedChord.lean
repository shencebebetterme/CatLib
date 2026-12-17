/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:15:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularChord

/-! # Excluding the balanced regular chord in a hexagon -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.Chords
open Module Reflection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n i j : ℕ} {D : ℕ → ℕ → End ℂ V}

private theorem hexagon (a : Proper n i j) (hn : n = 5) (hi : j = i+3) :
    ∃ k l u v s t : ℕ, Interior n i j k ∧ Interior n i j l ∧
      Interior n i j u ∧ Interior n i j v ∧ Same i j k u ∧ Same i j v l ∧
      k ≠ u ∧ v ≠ l ∧ k ≠ left n i ∧ k ≠ right n i ∧ l ≠ left n i ∧ l ≠ right n i ∧
      Proper n s t ∧ (s = k ∧ t = v ∨ s = v ∧ t = k) ∧ l ≠ s ∧ l ≠ t ∧ u ≠ s ∧ u ≠ t := by
  have h := a.2.1
  subst n j
  have : i ≤ 2 := by omega
  interval_cases i
  · exact ⟨2,4,1,5,2,5,by unfold Interior Same Proper left right; decide⟩
  · exact ⟨3,5,2,0,0,3,by unfold Interior Same Proper left right; decide⟩
  · exact ⟨4,0,3,1,1,4,by unfold Interior Same Proper left right; decide⟩

/-- The short diagonal at an endpoint of A moves A. The two remote
short diagonals therefore have the same centralizer. A second diameter
would have to commute with the entire diagram. -/
theorem Diagram.not_regular (d : Diagram n D) (big : 5 ≤ n) (a : Proper n i j) :
    ¬ Regular (D i j) := by
  intro reg
  obtain ⟨hn,hi⟩ := d.balanced big a reg
  obtain ⟨k,l,u,v,s,t,hk,hl,hu,hv,ku,vl,ne₁,ne₂,k₁,k₂,l₁,l₂,st,ends,ls,lt,us,ut⟩ :=
    hexagon a hn hi
  let S (m) := D (left n m) (right n m)
  have miss (m b c : ℕ) (hm : Interior n i j m) (bc : b ≤ c) (cn : c ≤ n)
      (mb : m ≠ b) (mc : m ≠ c) : Commute (S m) (D b c) := by
    by_contra e
    exact (d.endpoint big hm.1 bc cn e).elim (fun f => mb f.symm) (fun f => mc f.symm)
  have ii : i ≤ n := (Nat.le_of_add_right_le a.1).trans a.2.1
  have pr := short_proper big ii
  have same (Y) (h : Commute (S l) Y) : Commute (S k) Y :=
    reg.transfer (d.short_end big a reg) (d.short_comm big a hl.1 hl.2.1 hl.2.2)
      (d.short_comm big a hk.1 hk.2.1 hk.2.2)
      (miss _ _ _ hl (Nat.le_of_add_right_le pr.1) pr.2.1 l₁ l₂)
      (miss _ _ _ hk (Nat.le_of_add_right_le pr.1) pr.2.1 k₁ k₂)
      (d.nonscalar (short_required big hl.1)) h
  have le := Nat.le_of_add_right_le st.1
  have fixed : Commute (D s t) (D i j) := by
    by_contra move
    exact d.hits big a reg hk hu ku ne₁ move (miss _ _ _ hu le st.2.1 us ut)
      (same _ (miss _ _ _ hl le st.2.1 ls lt))
  obtain ⟨b,c,bc,cn,move⟩ := d.moves s t ⟨st,.inl ⟨hn,trivial⟩⟩
  have active : ¬ Commute (D b c) (D i j) := fun h => move (reg.abelian _ _ fixed h)
  have crosses := d.cross _ _ _ _ le st.2.1 bc cn move
  unfold Cross at crosses
  have fk : Commute (S k) (D b c) := miss _ _ _ hk bc cn (by omega) (by omega)
  have fv : Commute (S v) (D b c) := miss _ _ _ hv bc cn (by omega) (by omega)
  have fl : Commute (S l) (D b c) :=
    reg.transfer (d.short_end big a reg) (d.short_comm big a hk.1 hk.2.1 hk.2.2)
      (d.short_comm big a hl.1 hl.2.1 hl.2.2)
      (miss _ _ _ hk (Nat.le_of_add_right_le pr.1) pr.2.1 k₁ k₂)
      (miss _ _ _ hl (Nat.le_of_add_right_le pr.1) pr.2.1 l₁ l₂)
      (d.nonscalar (short_required big hk.1)) fk
  exact d.hits big a reg hv hl vl ne₂ active fl fv

end CatLib.Frobenius.RankOneUpdate.Chords
