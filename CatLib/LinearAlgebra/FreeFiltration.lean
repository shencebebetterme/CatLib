/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:26:00 +08:00
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Freeness from free successive quotients

Extend a basis of a stable submodule by lifting a basis from a submodule
of the quotient. Stability is required of the whole span, so the lifts
need not themselves generate a stable complement.
-/

@[expose] public section
namespace CatLib
open Module Submodule Set
universe u

theorem free_of_stable_quotients {B : Type*} [Ring B] {M : Type u}
    [AddCommGroup M] [Module B M] (stable : Submodule B M → Prop)
    (zero : stable ⊥)
    (union : ∀ {ι : Type u} [Nonempty ι] (p : ι → Submodule B M), Directed (· ≤ ·) p →
      (∀ i, stable (p i)) → stable (⨆ i, p i))
    (step : ∀ P, stable P → P ≠ ⊤ →
      ∃ N : Submodule B (M ⧸ P), N ≠ ⊥ ∧ Module.Free B N ∧ stable (N.comap P.mkQ)) :
    Module.Free B M := by
  classical
  let good : Set (Set M) := {s | LinearIndepOn B id s ∧ stable (span B s)}
  have empty : ∅ ∈ good := ⟨linearIndepOn_empty _ _, by rwa [span_empty]⟩
  obtain ⟨s,_,hs⟩ := by
    refine zorn_subset_nonempty good ?_ ∅ empty
    intro c hc cc ne
    refine ⟨⋃₀ c, ⟨linearIndepOn_sUnion_of_directed cc.directedOn
      (fun x hx => (hc hx).1), ?_⟩, fun _ => subset_sUnion_of_mem⟩
    have : Nonempty c := ne.to_subtype
    rw [sUnion_eq_iUnion, span_iUnion]
    refine union _ ?_ (fun i => (hc i.property).2)
    intro i j
    obtain ⟨a,ha,hi,hj⟩ := cc.directedOn i i.property j j.property
    exact ⟨⟨a,ha⟩,span_mono hi,span_mono hj⟩
  let P := span B s
  have full : P = ⊤ := by
    by_contra ne
    obtain ⟨N,nz,free,stable'⟩ := step P hs.prop.2 ne
    let b := Module.Free.chooseBasis B N
    choose v hv using fun i => P.mkQ_surjective (N.subtype (b i))
    have eq : P.mkQ ∘ v = N.subtype ∘ b := funext hv
    have ind : LinearIndependent B (P.mkQ ∘ v) := by
      rw [eq]
      exact b.linearIndependent.map' _ (ker_subtype _)
    have disj := range_ker_disjoint ind
    rw [ker_mkQ] at disj
    have im : (span B (range v)).map P.mkQ = N := by
      rw [map_span, ← range_comp, eq, range_comp, span_image, b.span_eq, Submodule.map_top, range_subtype]
    have ext : s ∪ range v ∈ good := by
      refine ⟨hs.prop.1.id_union (LinearIndependent.of_comp P.mkQ ind).linearIndepOn_id disj.symm, ?_⟩
      rw [← im, comap_map_eq, ker_mkQ] at stable'
      rw [span_union, sup_comm]
      exact stable'
    have le : span B (range v) ≤ P := span_le.mpr
      ((union_subset_iff.mp (hs.2 ext subset_union_left)).2.trans subset_span)
    exact nz (by rw [← im, eq_bot_iff, map_le_iff_le_comap, ← LinearMap.ker, ker_mkQ]; exact le)
  apply Module.Free.of_basis (Basis.mk hs.prop.1 _)
  simpa only [Set.image_id, ← Set.image_eq_range] using full.ge

end CatLib
