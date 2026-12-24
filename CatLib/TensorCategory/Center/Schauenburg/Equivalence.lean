/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:54:47 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.ModuleModel
public import CatLib.TensorCategory.Center.Schauenburg.Comparison
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor

/-! # The monoidal center of a category of central modules

Schauenburg, [*The monoidal center construction and bimodules*](https://doi.org/10.1016/S0022-4049(00)00040-2),
§4. Both sides use their existing relative products. The equivalence sends
a central right module to the same right module over the lifted algebra in
the center. Its half-braiding induces the original crossing on the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory Category MonoidalCategory Limits Functor.LaxMonoidal
open CentralStrength MonoidalEM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

attribute [local instance] tensorExact monoidalMonad invertible canonical exact_monad
  CentralMonObj.monoidal CentralMonObj.forgetLaxMonoidal modelMonoidal
open FusionCenter CentralLocal

local notation "D" => CategoryTheory.Equivalence.functor (model M)
local notation "V" => forgetModel M
local notation "Z" => mapEquivalence (CategoryTheory.Equivalence.functor (model M))
local notation "L" => liftAlgebra M

def changeModel : BraidedEquivalence (Center (RightModules M)) (Center (MonadModel M)) where
  equiv := (Z).asEquivalence
  braided := inferInstanceAs (Z).Braided

theorem model_crossing (X : Center (RightModules M)) (B : RightModules M) :
    μ (D) X.1 B ≫ (D).map (X.2.β B).hom =
      (((Z).obj X).2.β ((D).obj B)).hom ≫ μ (D) B X.1 := by
  rw [mapEquivalence_crossing]
  simp

/-- The equivalence on underlying categories requires no colimits in
the center. The monoidal structure will use coequalizers there. -/
def modelEquivalence : Center (MonadModel M) ≌ LocalModules (L) :=
  CentralLocal.equivalence M

def toLocal : Center (RightModules M) ≌ LocalModules (L) :=
  (changeModel M).equiv.trans (modelEquivalence M)

local notation "F" => CategoryTheory.Equivalence.functor (toLocal M)

theorem module_carrier (X : Center (RightModules M)) :
    ((F).obj X).obj.A.1 = X.1.A := rfl

theorem module_action (X : Center (RightModules M)) :
    ((F).obj X).obj.a.f = X.1.a := rfl

section
attribute [-instance] CentralMonObj.monoidal CentralMonObj.forgetLaxMonoidal
attribute [local instance] monoidal free MonoidalEM.forget adjunction projection

theorem fromModel_map {X Y : Center (MonadModel M)} (f : X ⟶ Y) :
    ((modelEquivalence M).functor.map f).hom.f.f = (V).map f.f :=
  RelativeCenter.induced_map (rightModuleMonad M).adj f

end

theorem module_map {X Y : Center (RightModules M)} (f : X ⟶ Y) :
    ((F).map f).hom.f.f = f.f.f := fromModel_map M ((Z).map f)

theorem before_quotient (X : Center (MonadModel M)) (B : MonadModel M) :
    μ (V) X.1 B ≫ (V).map (X.2.β B).hom =
      ((((modelEquivalence M).functor.obj X).obj.A.2.β ((V).obj B)).hom) ≫ μ (V) B X.1 := by
  let Z' : @Center (RightModules M) _ (MonoidalEM.monoidal (rightModuleMonad M)) := X
  exact CentralLocal.crossing Z' (show RightModules M from B)

/-- Moving a module past a central module is determined on pure tensors.
The two projections are the usual coequalizers of the middle actions. -/
theorem module_crossing (X : Center (RightModules M)) (B : RightModules M) :
    CentralMonObj.tensorQuotient X.1 B ≫ (X.2.β B).hom.f =
      (((F).obj X).obj.A.2.β B.A).hom ≫ CentralMonObj.tensorQuotient B X.1 := by
  rw [← model_tensor, ← model_tensor]
  change (_ ≫ _) ≫ (V).map ((D).map (X.2.β B).hom) = _
  rw [assoc, ← Functor.map_comp, model_crossing, Functor.map_comp]
  erw [← assoc, before_quotient M ((Z).obj X) ((D).obj B), assoc]
  rfl

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]

def fromModel : BraidedEquivalence (Center (MonadModel M)) (LocalModules (L)) :=
  algebraEquivalence M

/-- Schauenburg’s equivalence for an arbitrary commutative central algebra. -/
def moduleEquivalence : BraidedEquivalence (Center (RightModules M)) (LocalModules (L)) :=
  (changeModel M).trans (fromModel M)

end CatLib.Schauenburg
