/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:01:05 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Positive
public import CatLib.TensorCategory.Deequivariantization.CentralLinear

/-! # Linearity of the two central comparison functors

The Schauenburg functor leaves each underlying morphism unchanged.
In particular both directions are linear over any commutative semiring
over which tensoring in the original category is bilinear.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]


namespace Schauenburg
open scoped CentralMonObj
attribute [local instance] Center.TensorColimits.createsShape
  CentralMonObj.monoidalPreadditive CentralMonObj.monoidalLinear

variable (M : C) [MonObj M] [CentralMonObj M]

/-- The center comparison is additive and linear before imposing any
exactness or rigidity on the module category. -/
def linearModuleEquivalence :
    LinearBraidedEquivalence k (Center (RightModules M))
      (LocalModules (CentralLocal.liftAlgebra M)) where
  equiv := toLocal M
  braided := (moduleEquivalence M).braided
  additive := ⟨by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    apply Center.ext
    change ((toLocal M).functor.map (f + g)).hom.f.f =
      ((toLocal M).functor.map f).hom.f.f + ((toLocal M).functor.map g).hom.f.f
    rw [module_map, module_map, module_map]
    rfl⟩
  linear := ⟨by
    intro X Y f r
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    apply Center.ext
    change ((toLocal M).functor.map (r • f)).hom.f.f = r • ((toLocal M).functor.map f).hom.f.f
    rw [module_map, module_map]
    rfl⟩

/-- Schauenburg’s comparison as a linear braided equivalence for a
commutative algebra specified in the center. -/
def linearEquivalence (A : Center C) [MonObj A] [IsCommMonObj A] :
    LinearBraidedEquivalence k (Center (RightModules (carrier A))) (LocalModules A) :=
  linearModuleEquivalence k (carrier A)

end Schauenburg

namespace CentralCondensation

variable [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
attribute [local instance] positive

/-- Linearity for the original positive-lift functor, without assuming
that its module category is rigid. -/
def linearPositiveEquivalence :
    letI : MonoidalPreadditive (RightModules A) := CentralMonObj.monoidalPreadditive A
    letI : MonoidalLinear k (RightModules A) := CentralMonObj.monoidalLinear k A
    LinearBraidedEquivalence k (LocalModules (centralAlgebra A).X) (Center (RightModules A)) := by
  letI : MonoidalPreadditive (RightModules A) := CentralMonObj.monoidalPreadditive A
  letI : MonoidalLinear k (RightModules A) := CentralMonObj.monoidalLinear k A
  exact {
    equiv := (positiveEquivalence A).equiv
    braided := (positiveEquivalence A).braided
    additive := ⟨by intros; exact Center.ext _ _ (Monad.Algebra.Hom.ext rfl)⟩
    linear := ⟨by intros; exact Center.ext _ _ (Monad.Algebra.Hom.ext rfl)⟩ }

end CentralCondensation
end CatLib
