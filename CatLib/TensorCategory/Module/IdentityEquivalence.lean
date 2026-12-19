/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:00:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.IdentityRestriction

/-! # Equivalence of dual categories under an equivariant identity -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [s : MonoidalLeftAction C M] [RightRigidCategory C] (d : Comparison s)

def Comparison.symm : Comparison d.other where
  other := s
  linear := @ModuleFunctor.linear C _ _ M M _ _ d.other s (backward s d.other d.linear)

theorem Comparison.symm_iso (X : C) (m : M) :
    iso d.other s d.symm.linear X m = (iso s d.other d.linear X m).symm :=
  Iso.ext (backward_map s d.other d.linear X m)

def cancel (r : @Functor.LeftLinear M M _ _ (𝟭 M) C _ _ d.other s)
    (h : ∀ X m, iso d.other s r X m = (iso s d.other d.linear X m).symm)
    (F : ModuleFunctor C M M) :
    (map d).obj ((@map C M _ _ _ d.other _ ⟨s,r⟩).obj F) ≅ F := by
  let G := change d.other s r F
  have w (X : C) (m : M) :
      μₗ (change s d.other d.linear G).toFunctor X m = μₗ F.toFunctor X m := by
    unfold G
    rw [change_map,change_map,h,h]
    simp only [change,ModuleFunctor.comp,Functor.comp_obj,Functor.comp_map,forward,backward,
      Functor.id_obj,Functor.id_map,Iso.symm_inv,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
      ← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]
  refine ModuleFunctor.isoMk (Iso.refl F.toFunctor) ?_ ?_ <;>
    intro X m <;> change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _ <;>
    rw [Category.comp_id,actionHomRight_id,Category.id_comp]
  · exact w X m
  · exact (w X m).symm


variable (k : Type*) [Field k] [Abelian M] [Linear k M]

def comparisonEquivalence :
    (letI := d.other; RightExactModuleFunctor C M M k) ≌ RightExactModuleFunctor C M M k where
  functor := mapExact d k
  inverse := @mapExact C M _ _ _ d.other _ d.symm k _ _ _
  unitIso := by
    refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _
      (@cancel C M _ _ _ d.other _ d.symm d.linear (fun X m => (congrArg Iso.symm (d.symm_iso X m)).symm) F.obj).symm) ?_
    let := d.other
    intro F G g
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    change g.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.hom.hom
    simp
  counitIso := by
    refine NatIso.ofComponents (fun F =>
      ObjectProperty.isoMk _ (cancel d d.symm.linear d.symm_iso F.obj)) ?_
    intro F G g
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    change g.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.hom.hom
    simp
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

instance mapExact_equivalence : (mapExact d k).IsEquivalence :=
  inferInstanceAs (comparisonEquivalence d k).functor.IsEquivalence

end CatLib.IdentityLineator
