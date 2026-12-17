/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleGram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Mixed

/-! # Hom dimensions in the two categories of translations

On the left use semisimplicity of the mixed category. On the right
the twist has not changed the action at all. Converting its lineators
to the evaluation convention gives the double dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite DualModuleCategory
open SemisimpleModuleModel.Twisted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

private theorem swap_ss {A : Type} [Category.{0} A] [Abelian A] [Linear ℂ A] [LocallyFinite ℂ A]
    (ss : ∀ a : A, IsFiniteSemisimple a) (X Y : A) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (Y ⟶ X) := by
  obtain ⟨n,p,h⟩ := hom_gram ℂ (fun b : Bool => if b then X else Y) (fun _ => ss _)
  exact (h true false).trans ((Finset.sum_congr rfl fun i _ => mul_comm (p true i) (p false i)).trans
    (h false true).symm)

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (M : SemisimpleModuleModel.{0} ℂ C)
    (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]
local notation "R" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
local notation "D" => DualModuleCategory C M.carrier ℂ
local notation "K" => DualModuleCategory D M.carrier ℂ

theorem hom_swap_left (L P : ModuleFunctor C M.carrier N) :
    Module.finrank ℂ (L ⟶ P) = Module.finrank ℂ (P ⟶ L) := by
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let (m : N) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := mixedAbelian M (M.restrict F)
  let := mixedFinite M (M.restrict F)
  let A (T : ModuleFunctor C M.carrier N) : RightExactModuleFunctor C M.carrier N ℂ := by
    let := ModuleFunctor.additiveOfAction T
    exact ⟨T,(Semisimple.exact_of_semisimple M.semisimple T.toFunctor).2,
      ModuleFunctor.linearOfAction ℂ T⟩
  let e (S T : ModuleFunctor C M.carrier N) : (S ⟶ T) ≃ₗ[ℂ] (A S ⟶ A T) :=
    { toFun f := ObjectProperty.homMk f, invFun f := f.hom, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [(e L P).finrank_eq, (e P L).finrank_eq]
  exact swap_ss (mixedSemisimple M (M.restrict F)).1 _ _

private theorem eval_swap (L P : ModuleFunctor D M.carrier M.carrier) :
    Module.finrank ℂ (L ⟶ P) = Module.finrank ℂ (P ⟶ L) := by
  let := finite_model M
  let := M.nonzero
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  let := (DualModuleCategory.fusion ℂ M.semisimple M.indecomposable).rigid
  let := linearModuleCategory ℂ (show IsExactModuleAction C M.carrier from
    fun _ _ _ => projective_of_semisimple M.semisimple _)
  let := multifusion (C := D) ℂ M.semisimple
  let := (multifusion (C := D) ℂ M.semisimple).rigid
  let (m : M.carrier) : (actionRight D m).Additive := Functor.additive_of_preserves_binary_products _
  let A (T : ModuleFunctor D M.carrier M.carrier) : K := by
    let := ModuleFunctor.additiveOfAction T
    exact mop ⟨T,(Semisimple.exact_of_semisimple M.semisimple T.toFunctor).2,
      ModuleFunctor.linearOfAction ℂ T⟩
  let e (S T : ModuleFunctor D M.carrier M.carrier) : (S ⟶ T) ≃ₗ[ℂ] (A S ⟶ A T) :=
    { toFun f := (ObjectProperty.homMk f).mop, invFun f := f.unmop.hom, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [(e L P).finrank_eq, (e P L).finrank_eq]
  exact swap_ss (IsMultifusionCategory.semisimple (k := ℂ)) _ _

attribute [local instance] SemisimpleModuleModel.Twisted.right

local instance rightSource : MonoidalLeftAction Rᴹᵒᵖ M.carrier :=
  monoidalOppositeLeftAction R M.carrier
local instance rightTarget : MonoidalLeftAction Rᴹᵒᵖ N :=
  monoidalOppositeLeftAction R N
local instance rightAdd (X : Rᴹᵒᵖ) : (actionLeft N X).Additive :=
  evaluationRight_additive ℂ C M.carrier X.unmop
local instance rightLin (X : Rᴹᵒᵖ) : (actionLeft N X).Linear ℂ :=
  evaluationRight_linear ℂ C M.carrier X.unmop

theorem hom_swap_right (L P : ModuleFunctor Rᴹᵒᵖ M.carrier N) :
    Module.finrank ℂ (L ⟶ P) = Module.finrank ℂ (P ⟶ L) := by
  let A (T : ModuleFunctor Rᴹᵒᵖ M.carrier N) :=
    fromRight (M := M) (F := F) ⟨T.toFunctor,T.linear⟩
  let e (S T : ModuleFunctor Rᴹᵒᵖ M.carrier N) : (S ⟶ T) ≃ₗ[ℂ] (A S ⟶ A T) :=
    { toFun f := @ModuleFunctor.Hom.mk D _ _ M.carrier M.carrier _ _ (evaluationAction ℂ C M.carrier)
        (evaluationAction ℂ C M.carrier) (A S) (A T) f.hom (fun Y m => f.comm Y m)
      invFun f := ⟨@ModuleFunctor.Hom.hom D _ _ M.carrier M.carrier _ _ (evaluationAction ℂ C M.carrier)
        (evaluationAction ℂ C M.carrier) (A S) (A T) f, fun Y m =>
        @ModuleFunctor.Hom.comm D _ _ M.carrier M.carrier _ _ (evaluationAction ℂ C M.carrier)
          (evaluationAction ℂ C M.carrier) (A S) (A T) f Y m⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [(e L P).finrank_eq, (e P L).finrank_eq]
  exact eval_swap M (A L) (A P)

end CatLib.MoritaClassification.HeckeRules
