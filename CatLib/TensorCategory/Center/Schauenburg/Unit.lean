/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:49:11 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Arbitrary
public import CatLib.TensorCategory.Condensation.LocalBraiding

/-! # The unit of Schauenburg’s comparison

The unit of the Eilenberg–Moore tensor product is the free module on
`𝟙_ C`. The central regular module maps to its image by the inverse left
unitor. Centrality follows by extending the unit of the induced functor
along the module action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
open CentralLocal CentralStrength MonoidalEM TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M]
  [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] monoidalMonad invertible canonical exact_monad
  monoidal free MonoidalEM.forget adjunction projection

local notation "T" => rightModuleMonad M
local notation "L" => liftAlgebra M
local notation "Z" => RelativeCenter.induced (CategoryTheory.Monad.adj (rightModuleMonad M))
local notation "F" => CentralLocal.comparison M
local notation "U" => LocalModules.forget (liftAlgebra M)


theorem induced_unit : (ε (Z)).f = (T).η.app (𝟙_ C) := by
  rw [RelativeCenter.induced_ε]
  exact (Adjunction.IsMonoidal.leftAdjoint_ε (adj := (T).adj)).symm

/-- The inverse left unitor, as an arrow in the center. -/
def unitArrow : (L) ⟶ (Z).obj (𝟙_ _) :=
  (λ_ (L)).inv ≫ (ε (Z)) ▷ (L) ≫ ((F).obj (𝟙_ _)).obj.a

theorem unitArrow_f : (unitArrow M).f = (λ_ M).inv := by
  rw [unitArrow, Center.comp_f, Center.leftUnitor_inv_f, Center.comp_f,
    Center.whiskerRight_f, induced_unit]
  change _ ≫ (T).map ((T).η.app (𝟙_ C)) ≫ (T).μ.app (𝟙_ C) = _
  rw [Monad.right_unit, comp_id]
  rfl

omit [CentralMonObj M] [HasReflexiveCoequalizers C] [Polyad.TensorExact C] in
/-- The free module on the unit is isomorphic to the regular module. -/
theorem regular_action :
    (λ_ M).inv ▷ M ≫ ((T).free.obj (𝟙_ C)).a = MonObj.mul (X := M) ≫ (λ_ M).inv := by
  rw [RightModules.free_action, leftUnitor_inv_naturality]
  monoidal

omit [CentralMonObj M] [HasReflexiveCoequalizers C] [Polyad.TensorExact C] in
theorem regular_unit :
    MonObj.one (X := M) ≫ (λ_ M).inv = (T).η.app (𝟙_ C) := by
  rw [leftUnitor_inv_naturality, unitors_inv_equal]
  rfl

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Unit comparison with the ordinary tensor unit of local modules. -/
def unitIso : 𝟙_ (LocalModules (L)) ≅ (F).obj (𝟙_ _) := by
  let : IsIso (unitArrow M).f := by rw [unitArrow_f]; infer_instance
  refine (IsLocalModule (L)).isoMk (Monad.Algebra.isoMk (Center.isoMk (unitArrow M)) ?_)
  apply Center.ext
  change (unitArrow M).f ▷ M ≫ ((T).free.obj (𝟙_ C)).a =
    MonObj.mul (X := M) ≫ (unitArrow M).f
  rw [unitArrow_f]
  exact regular_action M

theorem unit_fac :
    ε (U) ≫ (U).map (unitIso M).hom = ε (Z) := by
  apply Center.ext
  rw [Center.comp_f, induced_unit]
  change ((MonObj.one (X := M) ≫ (𝟙 M ≫ 𝟙 M)) ≫ 𝟙 M) ≫ (unitArrow M).f = _
  simp only [comp_id, unitArrow_f]
  exact regular_unit M

end CatLib.Schauenburg
