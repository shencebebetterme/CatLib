/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:05:24 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Equivariantization.Along

/-! # Braided equivariantization on tensor equivalences

The tensor comparison uses the tensorator of the underlying functor.
The braiding equation can therefore be checked after forgetting the
equivariant structures.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k G C D : Type*} [Field k] [Group G] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]

section Compare
variable [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    [TensorGroupAction k G C] [TensorGroupAction k G D]
    [IsBraidedGroupAction G C] [IsBraidedGroupAction G D]

/-- A module equivalence with monoidal lineators and a braided underlying
functor induces a linear braided equivalence on equivariant objects. -/
def EquivariantObject.braidedMapEquivalence (e : ModuleEquivalence (Discrete G) C D)
    [e.toFunctor.Braided] [e.toFunctor.Additive] [e.toFunctor.Linear k]
    (p : ∀ g : G, (lineatorIso e.toFunctor g).hom.IsMonoidal) :
    LinearBraidedEquivalence k (EquivariantObject G C) (EquivariantObject G D) := by
  let F := e.toModuleFunctor
  let := mapFunctorMonoidal F p
  let : (mapFunctor F).Braided := { (inferInstance : (mapFunctor F).Monoidal) with
    braided := fun X Y => EquivariantObject.Hom.ext
      (Functor.LaxBraided.braided (F := e.toFunctor) X.obj Y.obj) }
  exact { equiv := mapEquivalence e
          braided := inferInstanceAs (mapFunctor F).Braided
          additive := inferInstanceAs (mapFunctor F).Additive
          linear := inferInstanceAs ((mapFunctor F).Linear k) }

end Compare

namespace CategoricalGroupAction
variable (G) [CategoricalGroupAction G D] [TensorGroupAction k G D]
    [IsBraidedGroupAction G D] (E : LinearBraidedEquivalence k C D)

theorem braidedAlong :
    letI := alongEquivalence G E.equiv
    letI := tensorAlong G E.equiv k
    IsBraidedGroupAction G C := by
  let := E.equiv.inverseMonoidal
  let := inverseBraided E.equiv
  let := alongEquivalence G E.equiv
  let := tensorAlong G E.equiv k
  constructor
  intro g
  let : (act D g).Braided := IsBraidedGroupAction.braidedFunctor g
  exact Functor.LaxBraided.braided (F := (E.equiv.functor ⋙ act D g) ⋙ E.equiv.inverse)

/-- Pull the action back along any braided equivalence. -/
def braidedComparison :
    letI := alongEquivalence G E.equiv
    letI := tensorAlong G E.equiv k
    letI := braidedAlong G E
    LinearBraidedEquivalence k (EquivariantObject G C) (EquivariantObject G D) := by
  let := alongEquivalence G E.equiv
  let := tensorAlong G E.equiv k
  let := braidedAlong G E
  let M := comparison G E.equiv
  let : M.toFunctor.Braided := E.braided
  let : M.toFunctor.Additive := E.additive
  let : M.toFunctor.Linear k := E.linear
  exact EquivariantObject.braidedMapEquivalence M (along_lineator G E.equiv)

end CategoricalGroupAction
end CatLib
