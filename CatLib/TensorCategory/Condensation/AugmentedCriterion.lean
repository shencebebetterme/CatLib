/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:48:30 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.Extensions
public import CatLib.TensorCategory.Module.AugmentedImage

/-! # Testing balance at the tensor unit

A monoidal natural transformation out of a composite through the forgetful
functor of local modules is balanced at every object as soon as its component
at the tensor unit recovers the character. The domain may be reindexed by
any strong monoidal functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable {C W : Type*} [Category* C] [Category* W] [MonoidalCategory C] [MonoidalCategory W]
    [BraidedCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (A : C) [MonObj A] [IsCommMonObj A] (R : W ⥤ LocalModules A) [R.Monoidal]

local notation "U" => forget A

/-- The action is recovered from the unit and tensor comparisons. -/
theorem action_of_monoidal (M : W) :
    ((R.obj M).obj.A ◁ (U).map (ε R)) ≫ μ (R ⋙ U) M (𝟙_ W) ≫
      (R ⋙ U).map (ρ_ M).hom = (R.obj M).obj.a := by
  rw [comp_μ, Category.assoc,Functor.comp_map]
  change (U).obj (R.obj M) ◁ (U).map (ε R) ≫ μ (U) _ _ ≫ _ = _
  erw [μ_natural_right_assoc,← (U).map_comp,← (U).map_comp,← right_unitality,forget_tensorator]
  exact quotient_rightUnitor A (R.obj M).obj

variable {D : Type*} [Category* D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (T : W ⥤ D) [T.Monoidal]
    (q : (R ⋙ forget A) ⋙ F ⟶ T) [q.IsMonoidal]
    (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (w : F.map ((forget A).map (ε R)) ≫ q.app (𝟙_ W) = χ.hom ≫ ε T)

include w in
/-- The image character determines the balancing relation on the whole
functor, including objects which are not free. -/
theorem balance_of_unit (M : W) :
    F.map (R.obj M).obj.a ≫ q.app M =
      (RightModules.augmentedMonadAction F (Mon.mk A) χ).act.app (R.obj M).obj.A ≫ q.app M := by
  let X := (R.obj M).obj.A
  apply (cancel_epi (μ F X A)).mp
  change _ = μ F X A ≫
    (Functor.OplaxMonoidal.δ F X A ≫ F.obj X ◁ χ.hom ≫ (ρ_ (F.obj X)).hom) ≫ q.app M
  erw [Category.assoc,Functor.Monoidal.μ_δ_assoc,← action_of_monoidal A R M,
    F.map_comp, F.map_comp]
  simp only [Category.assoc]
  erw [← μ_natural_right_assoc]
  suffices s : F.obj X ◁ F.map ((U).map (ε R)) ≫
      μ ((R ⋙ U) ⋙ F) M (𝟙_ W) ≫ ((R ⋙ U) ⋙ F).map (ρ_ M).hom ≫ q.app M =
      F.obj X ◁ χ.hom ≫ (ρ_ (F.obj X)).hom ≫ q.app M by
    rw [comp_μ,Category.assoc] at s
    exact s
  erw [q.naturality,NatTrans.IsMonoidal.tensor_assoc,MonoidalCategory.tensorHom_def',
    Category.assoc,← whiskerLeft_comp_assoc,w,whiskerLeft_comp,Category.assoc,
    whisker_exchange_assoc,← right_unitality,rightUnitor_naturality]

end CatLib.LocalModules
