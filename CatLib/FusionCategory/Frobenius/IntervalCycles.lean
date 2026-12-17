/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:58:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalTriples
public import CatLib.FusionCategory.Frobenius.PentagonSupport
public import CatLib.FusionCategory.Frobenius.ShiftedCycles

/-! # Simple cycles of interval reflections in the trace test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid RankOneUpdate Constituent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def ReflectionCycle (ρ : Representation ℂ G V) (l : List G) : Prop :=
  l.Nodup ∧ ∃ a t, l = a::t ∧ (l ++ [a]).IsChain (fun x y => ¬ Commute (ρ x) (ρ y))

theorem ReflectionCycle.connected {ρ : Representation ℂ G V} {l : List G}
    (h : ReflectionCycle ρ l) : ConnectedSupport l := by
  obtain ⟨_,a,t,rfl,chain⟩ := h
  intro A B left right cover
  by_contra! all
  have path : (a::t).IsChain (fun x y => x ∈ A ↔ y ∈ A) := by
    apply chain.left_of_append.imp_of_mem_imp
    intro x y hx hy bad
    have one := Finset.mem_union.mp (cover (List.mem_toFinset.mpr hx))
    have two := Finset.mem_union.mp (cover (List.mem_toFinset.mpr hy))
    exact ⟨fun xA => two.resolve_right (fun yB => bad ((all x xA y yB).map ρ)),
      fun yA => one.resolve_right (fun xB => bad ((all y yA x xB).symm.map ρ))⟩
  have same : ∀ i ∈ a::t, i ∈ A ↔ a ∈ A := by
    clear * - path
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      obtain ⟨ab,s⟩ := List.isChain_cons_cons.mp path
      intro i hi
      rcases List.mem_cons.mp hi with rfl|ht
      · rfl
      exact (ih b s i ht).trans ab.symm
  by_cases ha : a ∈ A
  · exact left.2 (fun i hi => (same i (List.mem_toFinset.mp hi)).mpr ha)
  exact right.2 (fun i hi => (Finset.mem_union.mp (cover hi)).resolve_left
    (fun t => ha ((same i (List.mem_toFinset.mp hi)).mp t)))

variable {I : Type*} {n : ℕ} {w : Fin n → I} [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

def CycleTest (l : List (stabilizer w)) : Prop :=
  (∀ g ∈ l, ScalarPlusRankOne (ρ g)) → 4 ≤ l.length ∧ l.length ≤ finrank ℂ V ∧ ReflectionCycle ρ l

theorem trace_of_reflection_cycles (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {s : Set (stabilizer w)} (sub : s ⊆ intervalGenerators w)
    (rank : ∀ g ∈ s, ScalarPlusRankOne (ρ g))
    (test : ∀ t : List (stabilizer w), (∀ g ∈ t, g ∈ s) → 4 ≤ t.length →
      t.length ≤ finrank ℂ V → ReflectionCycle ρ t →
      IsIntegral ℤ (LinearMap.trace ℂ V (ρ t.prod)))
    (l : List (stabilizer w)) (hl : ∀ g ∈ l, g ∈ s) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod)) := by
  let X (i : s) := ρ i.val
  have two : Tests (Set.range X) 2 := by
    intro p hp len
    apply interval_two ρ q p _ len
    intro Y h
    obtain ⟨i,rfl⟩ := hp _ h
    exact ⟨_,sub i.property,rfl⟩
  rw [map_list_prod]
  refine shifted_cycles X (fun i => rank i.val i.property) two ?_ _ _ ?_ le_rfl
  · intro a t _ hi nodup chain
    let u := (a::t).map (Subtype.val : s → stabilizer w)
    have h : ReflectionCycle ρ u := by
      refine ⟨nodup.map Subtype.val_injective,a.val,t.map Subtype.val,rfl,?_⟩
      change List.IsChain _ ((a::t).map Subtype.val ++ [a].map Subtype.val)
      rw [← List.map_append]
      rw [List.isChain_map]
      exact chain
    have ht : ∀ g ∈ u, g ∈ s := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact i.property
    have e : IsIntegral ℤ (LinearMap.trace ℂ V (ρ u.prod)) := by
      by_cases long : 4 ≤ u.length
      · exact test u ht long (by simpa [u] using hi) h
      rw [map_list_prod]
      apply Hexagon.interval_triples ρ q sub rank
      · intro Y hy
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
        exact ⟨_,ht g hg,rfl⟩
      rw [List.length_map]
      omega
    rw [map_list_prod] at e
    simpa only [u,List.map_map,X,Function.comp_def] using e
  intro Y h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨g,hl g hg⟩,rfl⟩

theorem trace_three_letters (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (s : Finset (stabilizer w)) (sub : ↑s ⊆ intervalGenerators w)
    (rank : ∀ g ∈ s, ScalarPlusRankOne (ρ g)) (size : s.card ≤ 3)
    (l : List (stabilizer w)) (hl : ∀ g ∈ l, g ∈ s) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod)) := by
  refine trace_of_reflection_cycles ρ q sub rank ?_ l hl
  intro t ht lo _ cyc
  have le := Finset.card_le_card (show t.toFinset ⊆ s from
    fun g hg => ht g (List.mem_toFinset.mp hg))
  rw [List.toFinset_card_of_nodup cyc.1] at le
  omega

end CatLib.Frobenius.External
