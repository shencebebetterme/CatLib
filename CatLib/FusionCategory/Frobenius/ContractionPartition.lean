/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:42:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionSlots

/-! # A finite partition of edges by their incident vertices

Apply the partition twice, once for each orientation. When eliminating
an edge, keep the first endpoint as the name of the merged vertex.
The same operation also covers a loop at a single vertex.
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

structure Own (t : Finset V) (s : Finset E) (O : V → Finset E) : Prop where
  sub : ∀ u ∈ t, O u ⊆ s
  cover : ∀ e ∈ s, ∃ u ∈ t, e ∈ O u
  unique : ∀ u ∈ t, ∀ v ∈ t, ∀ e ∈ O u, e ∈ O v → u = v

def rest (t : Finset V) (u v : V) := (t.erase u).erase v

def combine (O : V → Finset E) (e : E) (u v : V) :=
  update O u ((O u ∪ O v).erase e)

theorem mem_rest {a : V} : a ∈ rest t u v ↔ a ≠ v ∧ a ≠ u ∧ a ∈ t := by
  simp [rest]

omit [DecidableEq E] in
theorem outside (h : Own t s O) (hu : u ∈ t) (hv : v ∈ t)
    (he : e ∈ O u ∨ e ∈ O v) {a : V} (ha : a ∈ rest t u v) : e ∉ O a := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_rest.mp ha
  exact fun he' => he.elim (fun h' => h₂ (h.unique a h₃ u hu e he' h'))
    (fun h' => h₁ (h.unique a h₃ v hv e he' h'))

theorem Own.merge (h : Own t s O) (hu : u ∈ t) (hv : v ∈ t)
    (he : e ∈ O u ∨ e ∈ O v) :
    Own (insert u (rest t u v)) (s.erase e) (combine O e u v) := by
  have hm {a : V} (ha : a ∈ rest t u v) : combine O e u v a = O a :=
    update_of_ne (mem_rest.mp ha).2.1 _ _
  have hh : combine O e u v u = (O u ∪ O v).erase e := update_self ..
  have hi {a : V} (ha : a ∈ rest t u v) {i : E} (hi : i ∈ O a) (he : i ∈ O u ∪ O v) :
      False := outside (e := i) h hu hv (Finset.mem_union.mp he) ha hi
  constructor
  · intro a ha i hia
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [hh] at hia
      obtain ⟨hne,h'⟩ := Finset.mem_erase.mp hia
      exact Finset.mem_erase.mpr ⟨hne,(Finset.mem_union.mp h').elim (fun h₁ => h.sub _ hu h₁) (fun h₂ => h.sub _ hv h₂)⟩
    · rw [hm ha] at hia
      exact Finset.mem_erase.mpr ⟨fun eq => outside h hu hv he ha (eq ▸ hia),
        h.sub a (mem_rest.mp ha).2.2 hia⟩
  · intro i hi
    obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
    obtain ⟨a,ha,hia⟩ := h.cover i his
    by_cases het : a = u ∨ a = v
    · refine ⟨u,Finset.mem_insert_self ..,?_⟩
      rw [hh,Finset.mem_erase,Finset.mem_union]
      exact ⟨hne,het.elim (fun e => .inl (e ▸ hia)) (fun e => .inr (e ▸ hia))⟩
    · have ha' := mem_rest.mpr (show a ≠ v ∧ a ≠ u ∧ a ∈ t from by tauto)
      exact ⟨a,Finset.mem_insert_of_mem ha',by rw [hm ha']; exact hia⟩
  · intro a ha b hb i hia hib
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · rw [hh] at hia
      rw [hm hb] at hib
      exact (hi hb hib (Finset.mem_of_mem_erase hia)).elim
    · rw [hm ha] at hia
      rw [hh] at hib
      exact (hi ha hia (Finset.mem_of_mem_erase hib)).elim
    · rw [hm ha] at hia
      rw [hm hb] at hib
      exact h.unique _ (mem_rest.mp ha).2.2 _ (mem_rest.mp hb).2.2 _ hia hib

end CatLib.Frobenius.Contraction
