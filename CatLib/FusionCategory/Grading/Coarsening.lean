/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:36:35 +08:00
-/
module

public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionRing.Grading.Coarsening

/-! # Change of grading group for fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k G H : Type*} [Field k] [IsAlgClosed k] [Group G] [Group H]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (p : G →* H)

/-- Coarsen the grading on the fusion ring, keeping the ambient category. -/
abbrev coarsen : FusionGrading k C H := PositiveBasis.Grading.coarsen γ p

theorem component_coarsen (h : H) (X : C) :
    (γ.coarsen p).component k C h X ↔
      ∀ i : SimpleClass C, (∃ f : i.rep ⟶ X, f ≠ 0) → p (γ.degree i) = h := Iff.rfl

theorem coarsen_faithful_iff (hf : γ.IsFaithful) :
    (γ.coarsen p).IsFaithful ↔ Function.Surjective p :=
  ⟨fun h x => let ⟨i,hi⟩ := h x; ⟨γ.degree i,hi⟩, fun h => h.comp hf⟩

end CatLib.FusionGrading
