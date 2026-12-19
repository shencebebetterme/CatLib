/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:12:53 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Actions
public import CatLib.TensorCategory.Condensation.LocalModules

/-! # The comparison from the center of modules to local modules in the center -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def liftAlgebra (M : C) [MonObj M] [CentralMonObj M] : Center C :=
  ⟨M,CentralMonObj.crossing M⟩

instance liftMon (M : C) [MonObj M] [CentralMonObj M] : MonObj (liftAlgebra M) where
  one := ⟨MonObj.one (X := M),CentralMonObj.one (A := M)⟩
  mul := ⟨MonObj.mul (X := M),CentralMonObj.mul (A := M)⟩
  one_mul := Center.ext _ _ (MonObj.one_mul M)
  mul_one := Center.ext _ _ (MonObj.mul_one M)
  mul_assoc := Center.ext _ _ (MonObj.mul_assoc M)

instance liftComm (M : C) [MonObj M] [CentralMonObj M] : IsCommMonObj (liftAlgebra M) where
  mul_comm := Center.ext _ _ (CentralMonObj.comm (A := M))

variable [Canonical M]
local notation "L" => liftAlgebra M
variable (A : Center (RightModules M))

def localObj : LocalModules (L) := by
  let B : RightModules (L) := RightModules.ofAction (X := inducedObj A) {
    act := ⟨A.1.a,by
      intro X
      rw [Center.tensor_β]
      simp only [Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
      exact central_action A X⟩
    unit := Center.ext _ _ A.1.action.unit
    assoc := by
      apply Center.ext
      simp only [Center.comp_f,Center.associator_inv_f,Center.whiskerRight_f,Center.whiskerLeft_f]
      exact A.1.action.assoc }
  exact ⟨B,Center.ext _ _ (show ((B.A.2.β M).hom ≫ ((σ).β A.1.A).hom) ≫ A.1.a = A.1.a by
    rw [assoc]
    exact locality A)⟩

def comparison (M : C) [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)] [Canonical M] :
    Center (RightModules M) ⥤ LocalModules (liftAlgebra M) where
  obj := localObj
  map {X Y} f := (IsLocalModule (liftAlgebra M)).homMk {
    f := (RelativeCenter.induced (rightModuleMonad M).adj).map f
    h := by
      apply Center.ext
      change (((RelativeCenter.induced (rightModuleMonad M).adj).map f).f ▷ M) ≫ Y.1.a =
        X.1.a ≫ ((RelativeCenter.induced (rightModuleMonad M).adj).map f).f
      rw [RelativeCenter.induced_map]
      exact f.f.h }
  map_id X := by
    apply ObjectProperty.hom_ext
    exact Monad.Algebra.Hom.ext ((RelativeCenter.induced (rightModuleMonad M).adj).map_id X)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact Monad.Algebra.Hom.ext ((RelativeCenter.induced (rightModuleMonad M).adj).map_comp f g)

/-- The underlying central object and central map are exactly the
ones given by the projection-formula construction. -/
theorem forget_eq :
    comparison M ⋙ (IsLocalModule (L)).ι ⋙ (rightModuleMonad (L)).forget =
      RelativeCenter.induced (T).adj := rfl


variable {A} {B : Center (RightModules M)}

def recoverMap (f : localObj A ⟶ localObj B) : A ⟶ B where
  f := ⟨f.hom.f.f,congrArg Center.Hom.f f.hom.h⟩
  comm X := by
    let g : A.1 ⟶ B.1 := ⟨f.hom.f.f,congrArg Center.Hom.f f.hom.h⟩
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (q A.1 X)).mp
    change q A.1 X ≫ (times g (𝟙 X)).f ≫ (B.2.β X).hom.f =
      q A.1 X ≫ (A.2.β X).hom.f ≫ (times (𝟙 X) g).f
    rw [first_nat_assoc,crossing,crossing_assoc,second_nat]
    exact (reassoc_of% (f.hom.f.comm X.A)) (q X B.1)

def fullyFaithful : (comparison M).FullyFaithful where
  preimage := recoverMap
  map_preimage f := by
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    apply Center.ext
    exact RelativeCenter.induced_map (T).adj (recoverMap f)
  preimage_map f := by
    apply Center.ext
    apply Monad.Algebra.Hom.ext
    exact RelativeCenter.induced_map (T).adj f

end CatLib.CentralLocal
