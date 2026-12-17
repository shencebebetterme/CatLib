/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:58:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupModel
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupSkeleton

/-! # Presentations of categorical groups (EGNO 2.11.5)

A presentation retains the actual cocycle. This permits independent universes
for objects and arrows, and gives the associator of the model on the nose.
The cohomology class enters the subsequent classification.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
universe u v

/-- Existence of an equivalence with strong monoidal forward functor.
The inverse inherits its monoidal structure by adjunction. -/
def MonoidallyEquivalent (C D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] : Prop :=
  ∃ E : C ≌ D, Nonempty E.functor.Monoidal

namespace MonoidallyEquivalent
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

theorem refl (C : Type*) [Category* C] [MonoidalCategory C] : MonoidallyEquivalent C C :=
  ⟨CategoryTheory.Equivalence.refl, ⟨inferInstanceAs (𝟭 C).Monoidal⟩⟩

theorem symm (h : MonoidallyEquivalent C D) : MonoidallyEquivalent D C := by
  obtain ⟨e, ⟨m⟩⟩ := h
  exact ⟨e.symm, ⟨e.inverseMonoidal⟩⟩

theorem trans (h : MonoidallyEquivalent C D) (k : MonoidallyEquivalent D E) :
    MonoidallyEquivalent C E := by
  obtain ⟨e, ⟨m⟩⟩ := h
  obtain ⟨f, ⟨n⟩⟩ := k
  exact ⟨e.trans f, ⟨inferInstanceAs (e.functor ⋙ f.functor).Monoidal⟩⟩

end MonoidallyEquivalent

/-- The skeletal presentation before passage to cohomology. -/
structure CategoricalGroupPresentation where
  /-- Group of isomorphism classes of objects. -/
  G : Type u
  [group : Group G]
  /-- Abelian group of automorphisms of the tensor unit. -/
  A : Type v
  [commGroup : CommGroup A]
  /-- Conjugation action on unit automorphisms. -/
  ρ : G →* MulAut A
  /-- Scalar of the associator. -/
  ω : G → G → G → A
  /-- Twisted pentagon (2.53). -/
  cocycle : IsTwistedThreeCocycle ρ ω

attribute [instance] CategoricalGroupPresentation.group CategoricalGroupPresentation.commGroup

namespace CategoricalGroupPresentation
variable (P : CategoricalGroupPresentation.{u,v})

/-- The monoidal groupoid represented by the data. -/
abbrev Model := CategoricalGroupModel P.ρ P.ω P.cocycle

theorem isCategoricalGroup : IsCategoricalGroup P.Model :=
  CategoricalGroupModel.isCategoricalGroup P.cocycle

end CategoricalGroupPresentation
end CatLib
