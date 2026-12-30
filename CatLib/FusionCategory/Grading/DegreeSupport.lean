/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:03:43 +08:00
-/
module

public import CatLib.FusionCategory.FusionGradings
public import CatLib.TensorCategory.Crossed.Support

/-! # Restriction of a group grading to the subgroup of occurring degrees -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- The subgroup of degrees of simple objects. -/
def support : Subgroup G :=
  (γ.lift (fusionPositiveBasis (C := C) k)).range

/-- Keep all simple degrees and discard the unused elements of the group. -/
def onSupport : FusionGrading k C γ.support where
  degree i := ⟨γ.degree i, ⟨_, γ.lift_degree (fusionPositiveBasis (C := C) k) i⟩⟩
  mul_degree i j l h := Subtype.ext (γ.mul_degree i j l h)

theorem onSupport_faithful : γ.onSupport.IsFaithful := by
  intro g
  obtain ⟨x,h⟩ := g.property
  obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
  exact ⟨i, Subtype.ext ((γ.lift_degree (fusionPositiveBasis (C := C) k) i).symm.trans h)⟩

instance supportFinite : Finite γ.support :=
  Finite.of_surjective γ.onSupport.degree γ.onSupport_faithful

theorem mem_support_iff (g : G) : g ∈ γ.support ↔ ∃ i, γ.degree i = g := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i,hi⟩ := γ.onSupport_faithful ⟨g,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (γ.onSupport.degree i).property

@[simp] theorem onSupport_degree_eq_one (i : SimpleClass C) :
    γ.onSupport.degree i = 1 ↔ γ.degree i = 1 :=
  Subtype.ext_iff

@[simp] theorem onSupport_neutral : γ.onSupport.neutralClasses = γ.neutralClasses := by
  apply SetLike.ext
  exact γ.onSupport_degree_eq_one

end CatLib.FusionGrading
