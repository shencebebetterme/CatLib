/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:27:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponent
public import CatLib.TensorCategory.Module.LineatorUnit

/-! # Positive bimodule structure of a charged component

The comparison to the positive bimodule is the identity on the left
module, with right lineator given by the charge. Its interchange and
tensor equations are exactly the positivity and charge hexagons.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear PositiveAction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive) (g : G)
local notation "M" => FiniteSemisimpleBimoduleCategory.carrier (P.piece g)
local notation "A" => picard b hb g
local notation "N" => FiniteSemisimpleBimoduleCategory.carrier (PicardModule.fusionBimodule A)

theorem right_tensor (X Y : C) (m : M) :
    (αₗ (mop X) (mop Y) (show N from m)).inv ≫ (b.iso g (Y ⊗ X) m).hom =
      X ⊴ₗ (b.iso g Y m).hom ≫ (b.iso g X (m ⊙ᵣ Y)).hom ≫ (αₗ (mop X) (mop Y) m).inv := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  apply (cancel_mono (αₗ (mop X) (mop Y) m).hom).mp
  rw [(A).positive_assoc_inv,SectionTransport.inverse_μ,Category.assoc,Category.assoc,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,b.tensor,
    b.natural g X (b.iso g Y m).hom,hb g X Y m]
  simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

/-- Identity on the original left module with right lineator the given charge. -/
def toPositive : BimoduleFunctor C C M N := by
  let F : M ⥤ N := 𝟭 M
  letI : F.LeftLinear C := (ModuleFunctor.id C M).linear
  letI : F.LeftLinear Cᴹᵒᵖ := ModuleLineator.ofTensor F
    (fun X m => b.iso g X.unmop m) (fun f m => b.charge g f.unmop m)
    (fun X _ _ f => b.natural g X.unmop f) (fun X Y m => right_tensor hb g X.unmop Y.unmop m)
  refine { toFunctor := F, interchange := ?_ }
  intro X m Y
  change (centralActionIso ((Center.ofBraided C).obj Y) X m).inv ≫
      Y ⊴ₗ 𝟙 (X ⊙ₗ m) ≫ (b.iso g Y (X ⊙ₗ m)).hom =
    X ⊴ₗ (b.iso g Y m).hom ≫ 𝟙 _ ≫ _
  erw [actionHomRight_id,Category.id_comp,Category.id_comp,hb g Y X m,Iso.inv_hom_id_assoc]
  rfl

/-- Positive normalization leaves the underlying left module unchanged. -/
def equivalence : BimoduleCategoryEquivalence C C M N := by
  let : (hb.toPositive g).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 M).IsEquivalence
  exact (hb.toPositive g).asEquivalence

end CatLib.PicardMultiplication.NeutralCharge.Positive
