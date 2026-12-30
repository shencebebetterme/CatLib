/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:42:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Coarsening
public import CatLib.FusionCategory.GradedComponents

@[expose] public section

/-! # Changing the group of a fusion grading -/

noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G H : Type*} [Group G] [Group H]
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Relabel the homogeneous components along a group isomorphism. -/
def FusionGrading.reindex (γ : FusionGrading k C G) (e : H ≃* G) : FusionGrading k C H :=
  γ.coarsen e.symm.toMonoidHom

@[simp] theorem FusionGrading.reindex_component (γ : FusionGrading k C G) (e : H ≃* G)
    (h : H) (X : C) :
    (γ.reindex e).component k C h X ↔ γ.component k C (e h) X := by
  constructor
  · exact fun hx i hi => e.symm_apply_eq.mp (hx i hi)
  · exact fun hx i hi => e.symm_apply_eq.mpr (hx i hi)


namespace FusionGrading

theorem reindex_faithful_iff (γ : FusionGrading k C G) (e : H ≃* G) :
    (γ.reindex e).IsFaithful ↔ γ.IsFaithful := by
  constructor
  · intro h g
    obtain ⟨i,hi⟩ := h (e.symm g)
    exact ⟨i,e.symm.injective hi⟩
  · exact fun h => e.symm.surjective.comp h

@[simp] theorem reindex_symm (γ : FusionGrading k C G) (e : H ≃* G) :
    (γ.reindex e).reindex e.symm = γ := by
  cases γ
  simp [reindex, coarsen, PositiveBasis.Grading.coarsen]

end FusionGrading
end CatLib
