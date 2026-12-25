/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:53:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Linear
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Small
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Embedding
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Transformations


/-! # The free finite colimit completion

The empty family of relations gives the category Fin(X) of §2.2.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

variable (k : Type u) [CommRing k]
  (X : Type u) [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

/-- No cokernel relations are imposed. -/
def empty : PEmpty.{u+1} → Relation X := PEmpty.elim

abbrev Large := Completion k (empty X)

abbrev FiniteClosure := Pairs.Representatives (Large k X)

/-- The inclusion of generators into the small model. -/
abbrev embed := gen k (empty X) ⋙ (Pairs.equivalence (Large k X)).inverse

theorem fullyFaithful : (embed k X).Full ∧ (embed k X).Faithful := by
  obtain ⟨_,_⟩ := (gen_iff k (empty X)).mpr (fun i => nomatch i)
  exact ⟨inferInstance,inferInstance⟩

instance : (embed k X).Linear k :=
  inferInstanceAs ((gen k (empty X) ⋙ (Pairs.equivalence (Large k X)).inverse).Linear k)

instance : (embed k X).Additive :=
  have : (Pairs.equivalence (Large k X)).inverse.Additive :=
    Pairs.additive _ (by infer_instance)
  inferInstanceAs (gen k (empty X) ⋙ (Pairs.equivalence (Large k X)).inverse).Additive

variable (E)

theorem universal_large :
    (onGenerators k (gen k (empty X)) E).IsEquivalence := by
  let J := onGenerators k (gen k (empty X)) E
  have ext (F G : Rex k (Large k X) E) (α : J.obj F ⟶ J.obj G) :
      ∃! β : F ⟶ G, J.map β = α := by
    have := Pairs.additive F.obj F.property.1
    have := Pairs.additive G.obj G.property.1
    have : PreservesFiniteColimits F.obj := F.property.1
    have : PreservesFiniteColimits G.obj := G.property.1
    have : F.obj.Linear k := F.property.2
    have : G.obj.Linear k := G.property.2
    obtain ⟨β,h,u⟩ := existsUnique_natTrans F.obj G.obj α.hom
    exact ⟨ObjectProperty.homMk β,ObjectProperty.hom_ext _ h,fun γ hg =>
      ObjectProperty.hom_ext _ (u γ.hom (congrArg InducedCategory.Hom.hom hg))⟩
  refine ⟨⟨fun {F G} {_ _} h => (ext F G _).unique h rfl⟩,
    ⟨fun {F G} α => (ext F G α).exists⟩,⟨fun H => ?_⟩⟩
  have h : Respects (empty X) H.obj := fun i => nomatch i
  exact ⟨⟨extend k H.obj h,inferInstance,inferInstance⟩,⟨ObjectProperty.isoMk _ (recover k H.obj h)⟩⟩

/-- Universal property at all finitely cocomplete linear targets. -/
theorem universal : (onGenerators k (embed k X) E).IsEquivalence := by
  let e := (Pairs.equivalence (Large k X)).symm
  have := Pairs.restrict_equivalence (k := k) e E
  have := universal_large k X E
  exact inferInstanceAs
    ((restrict (Pairs.along k e) E ⋙ onGenerators k (gen k (empty X)) E).IsEquivalence)

end CatLib.Kelly.Finite
