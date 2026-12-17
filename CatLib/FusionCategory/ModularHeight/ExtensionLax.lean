/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:21:18 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Module.ModuleBaseChange
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Restriction of scalars as a lax monoidal functor

For a morphism of commutative algebra objects, the quotient by balancing over
the larger algebra factors through the quotient for the smaller one. The
resulting lax tensor structure is compatible with both forgetful functors. -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits MonObj Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
  (i : B ⟶ A) [IsMonHom i]
local notation "R" => restrictScalars i
local notation "U" => Monad.forget (rightModuleMonad B)
local notation "V" => Monad.forget (rightModuleMonad A)

def restrictUnit : 𝟙_ (RightModules B) ⟶ (R).obj (𝟙_ _) := by
  refine ⟨i, ?_⟩
  change i ▷ B ≫ A ◁ i ≫ μ[A] = μ[B] ≫ i
  rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]

variable (M N : RightModules A)

omit [IsCommMonObj B] in
theorem restrict_balanced :
    ((R).obj M).a ▷ ((R).obj N).A ≫ tensorQuotient M N =
      (α_ M.A B N.A).hom ≫ M.A ◁ ((R).obj N).action.braidedLeftAction ≫ tensorQuotient M N := by
  have h : ((R).obj N).action.braidedLeftAction = i ▷ N.A ≫ N.action.braidedLeftAction := by
    change (β_ B N.A).hom ≫ N.A ◁ i ≫ N.a = i ▷ N.A ≫ (β_ A N.A).hom ≫ N.a
    rw [BraidedCategory.braiding_naturality_left_assoc]
  rw [h]
  change (M.A ◁ i ≫ M.a) ▷ N.A ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, tensorQuotient_balanced,
    associator_naturality_middle_assoc, whiskerLeft_comp, Category.assoc]

def restrictScalarsTensorator : (R).obj M ⊗ (R).obj N ⟶ (R).obj (M ⊗ N) := by
  let m := tensorDesc ((R).obj M) ((R).obj N) (tensorQuotient M N) (restrict_balanced i M N)
  have fac := tensorQuotient_desc ((R).obj M) ((R).obj N) (tensorQuotient M N)
    (restrict_balanced i M N)
  refine ⟨m, ?_⟩
  apply (cancel_epi (tensorQuotient ((R).obj M) ((R).obj N) ▷ B)).mp
  change _ ≫ m ▷ B ≫ ((R).obj (M ⊗ N)).a = _ ≫ ((R).obj M ⊗ (R).obj N).a ≫ m
  rw [← comp_whiskerRight_assoc, fac, tensorQuotient_action_assoc, fac]
  change tensorQuotient M N ▷ B ≫ (M ⊗ N).A ◁ i ≫ (M ⊗ N).a =
    (α_ M.A N.A B).hom ≫ M.A ◁ (N.A ◁ i ≫ N.a) ≫ tensorQuotient M N
  rw [← whisker_exchange_assoc, tensorQuotient_action, associator_naturality_right_assoc,
    whiskerLeft_comp, Category.assoc]

theorem restrict_unit_forget : ε U ≫ (U).map (restrictUnit i) = ε V := by
  change (η[B] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ i = η[A] ≫ (𝟙 _ ≫ 𝟙 _)
  simp [IsMonHom.one_hom]

theorem restrict_tensor_forget :
    Functor.LaxMonoidal.μ U ((R).obj M) ((R).obj N) ≫ (U).map (restrictScalarsTensorator i M N) =
      Functor.LaxMonoidal.μ V M N := by
  rw [forget_tensorator, forget_tensorator]
  exact tensorQuotient_desc _ _ _ (restrict_balanced i M N)

instance restrictLaxMonoidal : (R).LaxMonoidal := by
  letI : ((R) ⋙ U).LaxMonoidal := (inferInstance : (V).LaxMonoidal)
  letI (X Y : RightModules B) : Epi (Functor.LaxMonoidal.μ U X Y) := by
    rw [forget_tensorator]; infer_instance
  letI (X Y Z : RightModules B) : Epi (Functor.LaxMonoidal.μ U X Y ▷ (U).obj Z) := by
    rw [forget_tensorator]; infer_instance
  exact laxMonoidalOfComposite (R) U (restrictUnit i) (restrictScalarsTensorator i)
    (restrict_unit_forget i) (restrict_tensor_forget i)

theorem restrict_comp_unit : ε ((R) ⋙ U) = ε V := restrict_unit_forget i

theorem restrict_comp_tensor :
    Functor.LaxMonoidal.μ ((R) ⋙ U) M N = Functor.LaxMonoidal.μ V M N :=
  restrict_tensor_forget i M N

end CatLib.RightModules
