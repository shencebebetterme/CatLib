/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:50:32 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Unit

/-! # Schauenburg’s comparison preserves the relative product

For two central modules, both products coequalize the same middle
actions. The tensorator of the induced functor is already central.
Factoring it through the coequalizer in the center gives an isomorphism
on carriers and the right action descends along the same projection.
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

open RightModules
variable (X Y : Center (RightModules M))

/-- The central tensorator kills the two balancing arrows. -/
theorem balanced :
    ((F).obj X).obj.a ▷ ((F).obj Y).obj.A ≫ μ (Z) X Y =
      (α_ ((F).obj X).obj.A (L) ((F).obj Y).obj.A).hom ≫
      ((F).obj X).obj.A ◁ ((F).obj Y).obj.action.braidedLeftAction ≫ μ (Z) X Y := by
  apply Center.ext
  simp only [Center.comp_f, induced_tensor]
  have h := (relative M X.1 Y.1).condition
  rw [assoc] at h
  exact h

theorem action :
    (μ (Z) X Y) ▷ (L) ≫ ((F).obj (X ⊗ Y)).obj.a =
      (α_ ((F).obj X).obj.A ((F).obj Y).obj.A (L)).hom ≫
      ((F).obj X).obj.A ◁ ((F).obj Y).obj.a ≫ μ (Z) X Y := by
  apply Center.ext
  simp only [Center.comp_f, Center.whiskerRight_f, induced_tensor]
  exact quotient_action X.1 Y.1

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]


def tensorArrow : ((F).obj X ⊗ (F).obj Y : LocalModules (L)) ⟶ (F).obj (X ⊗ Y) :=
  (IsLocalModule (L)).homMk {
    f := tensorDesc _ _ _ (balanced M X Y)
    h := by
      let A := ((F).obj X).obj
      let B := ((F).obj Y).obj
      change tensorDesc A B _ (balanced M X Y) ▷ (L) ≫ _ =
        (A ⊗ B).a ≫ tensorDesc A B _ (balanced M X Y)
      apply (cancel_epi (tensorQuotient A B ▷ (L))).mp
      rw [← comp_whiskerRight_assoc, tensorQuotient_desc, tensorQuotient_action_assoc,
        tensorQuotient_desc]
      exact action M X Y }

@[reassoc] theorem tensor_fac :
    tensorQuotient ((F).obj X).obj ((F).obj Y).obj ≫ (U).map (tensorArrow M X Y) =
      μ (Z) X Y := tensorQuotient_desc _ _ _ (balanced M X Y)

variable [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]

/-- The quotient in the center is a quotient of the original pair in `C`. -/
theorem underlying_quotient :
    ReflexiveQuotient (X.1.a ▷ Y.1.A)
      ((α_ X.1.A M Y.1.A).hom ≫ X.1.A ◁ CentralMonObj.leftAction Y.1.action)
      (tensorQuotient ((F).obj X).obj ((F).obj Y).obj).f := by
  let A := ((F).obj X).obj
  let B := ((F).obj Y).obj
  let f := A.a ▷ B.A
  let g := (α_ A.A (L) B.A).hom ≫ A.A ◁ B.action.braidedLeftAction
  exact ⟨(relative M X.1 Y.1).pair, congrArg Center.Hom.f (coequalizer.condition f g),
    ⟨isColimitOfHasCoequalizerOfPreservesColimit (Center.forget C) f g⟩⟩

theorem tensor_isIso : IsIso (tensorArrow M X Y) := by
  have h := congrArg Center.Hom.f (tensor_fac M X Y)
  rw [Center.comp_f, induced_tensor] at h
  have : IsIso ((Center.forget C).map ((U).map (tensorArrow M X Y))) :=
    (underlying_quotient M X Y).iso (relative M X.1 Y.1) (𝟙 _) (𝟙 _) _
      (by rw [id_comp, comp_id]) (by rw [id_comp, comp_id]) (by rw [id_comp]; exact h)
  have := isIso_of_reflects_iso ((U).map (tensorArrow M X Y)) (Center.forget C)
  exact isIso_of_reflects_iso _ (U)

end CatLib.Schauenburg
