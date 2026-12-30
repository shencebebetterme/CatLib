/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:46:36 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.ChannelRecognition
public import CatLib.TensorCategory.Ribbon.ClosedCrossing

/-! # Realizing specified twists and dimensions over an arbitrary field

A family of unit scalars and a dimension vector on labelled simples
determine a unique ribbon structure exactly when the channel and closed
crossing equations hold. These are actual endomorphism identities, so the
criterion applies without first extracting scalar coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] [BraidedCategory C]

/-- Simultaneous realization of scalar twists and ribbon traces of identities.
The representatives are arbitrary, as are the characteristic and the simple
endomorphism algebras of the underlying fusion category. -/
theorem existsUnique_trace_iff {I : Type*} (e : I ≃ SimpleClass C)
    (θ : I → kˣ) (d : I → k) :
    (∃! r : RibbonStructure C, ∀ i,
      r.θ.hom.app (e i).rep = (θ i : k) • 𝟙 (e i).rep ∧
      ribbonTrace k r (e i).rep (𝟙 _) = d i) ↔
    ChannelConditions (θ ∘ e.symm) ∧
      ∀ i, (θ i : k) • crossingClosure (e i).rep ((e i).repᘁ) = d i • 𝟙 (𝟙_ C) := by
  have acts (r : RibbonStructure C)
      (h : ∀ i, r.θ.hom.app (e i).rep = (θ i : k) • 𝟙 (e i).rep) (j : SimpleClass C) :
      r.θ.hom.app j.rep = (θ (e.symm j) : k) • 𝟙 j.rep := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact h i
  constructor
  · rintro ⟨r,h,_⟩
    exact ⟨channelConditions_of_scalars _ r (acts r fun i => (h i).1),
      fun i => (scalar_twist_closure_iff r _ _ (h i).1).mpr (h i).2⟩
  rintro ⟨c,v⟩
  obtain ⟨r,h,uniq⟩ := (existsUnique_ribbon_scalars_iff _).mpr c
  refine ⟨r, ?_, fun s w => uniq s (acts s fun i => (w i).1)⟩
  intro i
  have hi : r.θ.hom.app (e i).rep = (θ i : k) • 𝟙 (e i).rep := by
    simpa only [Function.comp_apply, e.symm_apply_apply] using h (e i)
  exact ⟨hi, (scalar_twist_closure_iff r _ _ hi).mp (v i)⟩

end CatLib.RibbonStructure
