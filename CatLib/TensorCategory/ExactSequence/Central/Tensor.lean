/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:44:25 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Balanced

/-! # The tensorator on induced modules -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RigidCategory C]
local notation "H" => unitInternalHom a
open scoped CentralMonObj
local notation "K" => modules a
open Limits
variable [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "U" => Monad.forget (rightModuleMonad (A))

def tensorator (X Y : D) : (K).obj X ⊗ (K).obj Y ⟶ (K).obj (X ⊗ Y) := by
  let P := (K).obj X
  let Q := (K).obj Y
  let q := CentralMonObj.tensorQuotient P Q
  let m := CentralMonObj.tensorDesc P Q (productMap a X Y) (balanced a X Y)
  have fac : q ≫ m = productMap a X Y :=
    CentralMonObj.tensorQuotient_desc P Q _ (balanced a X Y)
  refine ⟨m, ?_⟩
  apply (cancel_epi (q ▷ (A))).mp
  change _ ≫ m ▷ (A) ≫ ((K).obj _).a = _ ≫ (P ⊗ Q).a ≫ m
  rw [← comp_whiskerRight_assoc,fac,productMap_action]
  erw [CentralMonObj.tensorQuotient_action_assoc P Q,fac]
  rfl

@[reassoc] theorem quotient_tensorator (X Y : D) :
    CentralMonObj.tensorQuotient ((K).obj X) ((K).obj Y) ≫ (tensorator a X Y).f =
      productMap a X Y :=
  CentralMonObj.tensorQuotient_desc _ _ _ (balanced a X Y)

def unitIso : 𝟙_ (RightModules (A)) ≅ (K).obj (𝟙_ D) :=
  letI := leftAction F
  (ModuleInternalHom.comparisonGeneratorIso (H)).symm

@[instance_reducible] def lax : (K).LaxMonoidal := by
  letI : ((K) ⋙ U).LaxMonoidal := a.rightAdjointLaxMonoidal
  letI (P Q : RightModules (A)) : Epi (μ (U) P Q) := by
    rw [CentralMonObj.forget_tensorator]
    infer_instance
  letI (P Q W : RightModules (A)) : Epi (μ (U) P Q ▷ (U).obj W) := by
    rw [CentralMonObj.forget_tensorator]
    infer_instance
  apply laxMonoidalOfComposite (K) (U) (unitIso a).hom (tensorator a)
  · apply (a.homEquiv _ _).symm.injective
    change F.map ((MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ e =
      (a.homEquiv _ _).symm ((a.homEquiv _ _) (η F))
    rw [comp_id,id_comp,comp_id,Equiv.symm_apply_apply,one_counit]
  · intro X Y
    rw [CentralMonObj.forget_tensorator]
    exact quotient_tensorator a X Y

end TensorFunctor
end CatLib
