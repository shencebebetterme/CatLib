/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:44:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionMerge

/-! # Eliminating an edge while preserving the scale

Choose a non-loop if possible. Otherwise the two partitions agree
vertex by vertex and each remaining edge belongs to a closed component.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {E V : Type} [DecidableEq E] [DecidableEq V]
    {t : Finset V} {s : Finset E} {O I : V → Finset E} {u v : V} {e : E}
variable {D : E → Type} [∀ e, Fintype (D e)] {k : Type} [Field k]
    {A : Atoms D k} {δ : k} {w : AbsoluteValue k ℝ≥0} {F : V → Table D k}

variable (ho : Own t s O) (hi : Own t s I)
include ho hi

omit [DecidableEq E] [DecidableEq V] in
theorem select_edge (hne : s.Nonempty) :
    ∃ e ∈ s, ∃ u ∈ t, ∃ v ∈ t, e ∈ O u ∧ e ∈ I v ∧ (u = v → O u = I u) := by
  by_cases h : ∃ e ∈ s, ∃ u ∈ t, ∃ v ∈ t, e ∈ O u ∧ e ∈ I v ∧ u ≠ v
  · obtain ⟨e,he,u,hu,v,hv,h₁,h₂,h₃⟩ := h
    exact ⟨e,he,u,hu,v,hv,h₁,h₂,fun eq => (h₃ eq).elim⟩
  obtain ⟨e,he⟩ := hne
  obtain ⟨u,hu,h₁⟩ := ho.cover e he
  obtain ⟨v,hv,h₂⟩ := hi.cover e he
  refine ⟨e,he,u,hu,v,hv,h₁,h₂,fun _ => ?_⟩
  ext i
  constructor
  · intro h'
    have hs := ho.sub u hu h'
    obtain ⟨a,ha,ha'⟩ := hi.cover i hs
    have heq : u = a := Classical.byContradiction fun ne => h ⟨i,hs,u,hu,a,ha,h',ha',ne⟩
    exact heq.symm ▸ ha'
  · intro h'
    have hs := hi.sub u hu h'
    obtain ⟨a,ha,ha'⟩ := ho.cover i hs
    have heq : a = u := Classical.byContradiction fun ne => h ⟨i,hs,a,ha,u,hu,ha',h',ne⟩
    exact heq ▸ ha'

variable [IsAlgClosed k] [CharZero k] (hc : Closed A δ w)
    (hw : IsNonarchimedean w) (hd : δ ≠ 0) (hd' : w δ ≤ 1)
    (hs : ∀ a ∈ t, Scaled A δ w (O a) (I a) (F a))
include hc hw hd hd' hs

theorem eliminate_scaled (hu : u ∈ t) (hv : v ∈ t) (he : e ∈ O u) (hf : e ∈ I v)
    (hsame : u = v → O u = I u) (x : Labels D) :
    ∀ a ∈ insert u (rest t u v),
      Scaled A δ w (combine O e u v a) (combine I e u v a) (eliminate F e u v a) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with h | ha
  · subst a
    simp only [combine,eliminate,update_self]
    by_cases h : u = v
    · subst v
      rw [ite_eq_left rfl,Finset.union_idempotent,Finset.union_idempotent]
      by_cases hcard : 1 < (O u).card
      · exact Scaled.internal he hf hcard (hs u hu)
      have hu' : O u = {e} := by
        have hh : (O u).card = 1 := by
          have := Finset.card_pos.mpr (show (O u).Nonempty from ⟨e,he⟩)
          omega
        obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
        rw [hi] at he
        rw [hi,Finset.mem_singleton.mp he]
      have hv' := (hsame rfl).symm.trans hu'
      have h := hs u hu
      rw [hu',hv'] at h
      rw [hu',hv',Finset.erase_singleton]
      exact Scaled.final hc hw hd h x
    · have he' : e ∉ O v := fun h' => h (ho.unique _ hu _ hv _ he h')
      have hf' : e ∉ I u := fun h' => h (hi.unique _ hu _ hv _ h' hf)
      rw [ite_eq_right h,Finset.erase_union_distrib,Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem he',Finset.erase_eq_of_notMem hf']
      exact Scaled.join hd' he hf
        (Finset.disjoint_left.mpr fun i hx hy =>
          h (ho.unique _ hu _ hv i (Finset.mem_of_mem_erase hx) hy))
        (Finset.disjoint_left.mpr fun i hx hy =>
          h (hi.unique _ hu _ hv i hx (Finset.mem_of_mem_erase hy)))
        (hs u hu) (hs v hv)
  · obtain ⟨_,hne,ha'⟩ := mem_rest.mp ha
    simp only [combine,eliminate,update_of_ne hne]
    exact hs a ha'

end CatLib.Frobenius.Contraction
