/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:51:58 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Tensor
public import CatLib.CategoryTheory.Monoidal.BraidedEquivalence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Braided descent to the existing category of local modules

Schauenburg, [*The monoidal center construction and bimodules*](https://doi.org/10.1016/S0022-4049(00)00040-2),
§4. We use the monoidal structure defined by coequalizers in the center
and the braiding induced by the ambient one on those coequalizers.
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

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]


local instance (X Y : LocalModules (liftAlgebra M)) : Epi (μ (U) X Y) := by
  rw [LocalModules.forget_tensorator]
  infer_instance

local instance (X Y W : LocalModules (liftAlgebra M)) :
    Epi (μ (U) X Y ▷ (U).obj W) := by
  rw [LocalModules.forget_tensorator]
  infer_instance

@[instance_reducible] def lax : (F).LaxMonoidal := by
  let : ((F) ⋙ (U)).LaxMonoidal := inferInstanceAs (Z).LaxMonoidal
  refine laxMonoidalOfComposite (F) (U) (unitIso M).hom (fun X Y => tensorArrow M X Y) (unit_fac M) ?_
  intro X Y
  rw [LocalModules.forget_tensorator]
  exact tensor_fac M X Y

variable [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]

@[instance_reducible, local instance] def strong : (F).Monoidal := by
  let := lax M
  let : IsIso (ε (F)) := (unitIso M).isIso_hom
  let : ∀ X Y, IsIso (μ (F) X Y) := fun X Y => tensor_isIso M X Y
  exact Functor.Monoidal.ofLaxMonoidal (F)

/-- The tensor comparison commutes with the projection of pure tensors. -/
@[reassoc] theorem comparison_tensor (X Y : Center (RightModules M)) :
    μ (U) ((F).obj X) ((F).obj Y) ≫ (U).map (μ (F) X Y) = μ (Z) X Y := by
  rw [LocalModules.forget_tensorator]
  exact tensor_fac M X Y

/-- The forgetful square with the projection-formula lift commutes monoidally. -/
theorem commutes :
    (eqToHom (show (F) ⋙ (U) = (Z) from rfl)).IsMonoidal where
  unit := by
    change (_ ≫ _) ≫ 𝟙 _ = _
    rw [comp_id]
    exact unit_fac M
  tensor X Y := by
    change (_ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [comp_id, id_tensorHom_id, id_comp]
    exact comparison_tensor M X Y

/-- The relative braiding in the center of modules descends to the ordinary
braiding of local modules. -/
@[instance_reducible] def braided : (F).Braided where
  braided X Y := by
    let A := (F).obj X
    let B := (F).obj Y
    apply (U).map_injective
    apply (cancel_epi (μ (U) A B)).mp
    erw [Functor.map_comp, ← assoc, comparison_tensor M X Y, Functor.map_comp]
    have h : μ (U) A B ≫ (U).map (β_ A B).hom =
        (β_ ((U).obj A) ((U).obj B)).hom ≫ μ (U) B A := by
      rw [LocalModules.forget_tensorator, LocalModules.forget_tensorator]
      exact LocalModules.quotient_braiding _ _ _
    erw [← assoc (μ (U) A B), h, assoc (β_ _ _).hom, comparison_tensor M Y X]
    exact Functor.LaxBraided.braided («F» := (Z)) X Y

/-- The equivalence for the tensor product of algebras over the right-module
monad and the native braided tensor product of local modules. -/
def algebraEquivalence :
    BraidedEquivalence (Center (RightModules M)) (LocalModules (L)) where
  equiv := CentralLocal.equivalence M
  braided := braided M

end CatLib.Schauenburg
