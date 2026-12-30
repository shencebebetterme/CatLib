/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:17 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.LocalModule.Map

/-! # Local modules and the canonical comparison of balanced products -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
open Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.LaxBraided] (A : C) [MonObj A] [IsCommMonObj A]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance : IsCommMonObj (F.obj A) := (F.mapCommMon.obj (CommMon.mk A)).comm

local notation "G" => LocalModules.map F A
local notation "U" => forget (F.obj A)

variable (e : ∀ M N : LocalModules A, IsIso (laxImageTensorator F (CommMon.mk A) M.obj N.obj))

include e in
/-- Invertibility on local pairs gives the canonical lift. -/
theorem isLaxLift_of_moduleTensorator : IsLaxLift (G) := by
  refine isLaxLift_map_of_tensorator F fun M N => ?_
  let := e M N
  exact (rightModuleMonad (F.obj A)).forget.map_isIso
    (laxImageTensorator F (CommMon.mk A) M.obj N.obj)

/-- A lax braided functor acts by a strong braided functor on local
modules as soon as its balanced comparison is invertible on local pairs. -/
@[instance_reducible] def mapBraidedOfModuleTensorator : (G).Braided :=
  mapBraidedOfLaxLift F (isLaxLift_of_moduleTensorator F A e)

/-- Forgetting the action after mapping is the same as applying the functor
to the original carrier. -/
def mapForgetIso : forget A ⋙ F ≅ (G) ⋙ (U) :=
  Iso.refl _

/-- The identification of carriers preserves the unit and the tensorator
for the composite lax structures. -/
theorem mapForgetIso_monoidal (lift : IsLaxLift (G)) :
    letI := mapBraidedOfLaxLift F lift
    letI := Functor.LaxMonoidal.comp (G) (U)
    NatTrans.IsMonoidal (mapForgetIso F A).hom := by
  have one := one_unitHom (G)
  have tensor := lift.tensorπ_tensorIso
  let := mapBraidedOfLaxLift F lift
  let := Functor.LaxMonoidal.comp (G) (U)
  constructor
  · rw [comp_ε (G) (U), forget_ε (F.obj A)]
    exact (Category.comp_id _).trans one.symm
  · intro M N
    rw [comp_μ (G) (U), forget_tensorator (F.obj A)]
    change μ (forget A ⋙ F) M N ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
      tensorπ ((G).obj M) ((G).obj N) ≫ (U).map (μ (G) M N)
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact (tensor M N).symm

end CatLib.LocalModules
