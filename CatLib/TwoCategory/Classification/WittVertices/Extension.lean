/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.Witt
public import CatLib.TwoCategory.NondegenerateDelooping
public import CatLib.TwoCategory.Classification.WittVertices.StrictExtension
public import CatLib.TwoCategory.Classification.WittVertices.UnitActions

@[expose] public section
/-! # Contexts on one object are deloopings of the endomorphisms of their units -/

universe u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter CatLib.TwoCategory
  CatLib.TwoCategory.Delooping

namespace CatLib.HigherCategory.MultifusionClassification.WittVertices

variable {k : Type u} [Field k] {A : SVectNondegenerate k} {X : WittContext.{u, u} k 0}
  (f : A ⟶ WittContext.endUnit X)

/-- A compatible braided equivalence to the endomorphisms of the unit of a context, as a functor to
those endomorphisms. -/
def intoUnit : A.carrier ⥤ X.1.toGrayCat.EndUnit 0 := f.functor

instance intoUnit_braided : (intoUnit f).Braided := f.braided

instance intoUnit_additive : (intoUnit f).Additive := f.equivalence.1

instance intoUnit_linear : (intoUnit f).Linear k := f.equivalence.2.1

instance intoUnit_isEquivalence : (intoUnit f).IsEquivalence := f.equivalence.2.2

/-- The compatibility of the equivalence with the maps from `sVect`. -/
def intoUnitIso : A.embedding ⋙ intoUnit f ≅ X.1.central.fn 0 := f.iso

instance intoUnitIso_isMonoidal : NatTrans.IsMonoidal (intoUnitIso f).hom := f.isMonoidal

end CatLib.HigherCategory.MultifusionClassification.WittVertices
