/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:39:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Change
public import Mathlib.CategoryTheory.EssentiallySmall


/-! # Small representatives with the original linear Hom spaces
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w



variable (P : Type v) [Category.{u} P] [EssentiallySmall.{u} P]

/-- Use the objects of a small model and keep the given Hom modules. -/
abbrev Representatives :=
  InducedCategory _ (equivSmallModel.{u} P).inverse.obj

abbrev inclusion : Representatives P ⥤ P :=
  inducedFunctor (equivSmallModel.{u} P).inverse.obj

instance : (inclusion P).IsEquivalence where
  essSurj := ⟨fun Z => ⟨(equivSmallModel.{u} P).functor.obj Z,
    ⟨((equivSmallModel.{u} P).unitIso.app Z).symm⟩⟩⟩

abbrev equivalence : Representatives P ≌ P := (inclusion P).asEquivalence

instance [HasFiniteColimits P] : HasFiniteColimits (Representatives P) :=
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence (inclusion P)⟩

variable {k : Type u} [CommRing k] [Preadditive P] [Linear k P]

instance : (equivalence P).functor.Linear k :=
  inferInstanceAs ((inclusion P).Linear k)

instance : (equivalence P).symm.functor.Linear k := inferInstanceAs ((equivalence P).inverse.Linear k)

end CatLib.Kelly.Pairs
