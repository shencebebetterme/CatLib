/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:44:58 +08:00
-/
module

public import CatLib.CategoryTheory.BifunctorSubstitution
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor

/-! # Transporting a balancing along a natural isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
open BifunctorSubstitution Functor.LaxLeftLinear
set_option maxHeartbeats 650000
variable {A B C M V : Type*} [Category* A] [Category* B] [Category* C] [Category* M] [Category* V]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A C]
    [MonoidalLeftAction A M]
set_option backward.isDefEq.respectTransparency false

variable (T : BalancedBifunctor A B M V) {U : B × M ⥤ V} (e : U ≅ T.toFunctor)

/-- Pull the balancing of T back to the prescribed underlying bifunctor U. -/
def transportBalance : BalancedBifunctor A B M V where
  toFunctor := U
  balance b a m := e.app (b ⊙ᵣ a,m) ≪≫ T.balance b a m ≪≫ (e.app (b,a ⊙ₗ m)).symm
  naturality f g h := by
    simp only [Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Iso.app_inv,Category.assoc]
    rw [e.hom.naturality_assoc,reassoc_of% T.naturality,e.inv.naturality]
  associativity b a d m := by
    simp only [Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Iso.app_inv,Category.assoc,
      Iso.inv_hom_id_app_assoc]
    rw [e.hom.naturality_assoc,reassoc_of% T.associativity,e.inv.naturality]
  unit b m := by
    simp only [Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Iso.app_inv,Category.assoc]
    rw [← e.inv.naturality,← Category.assoc _ (T.toFunctor.map _) _,T.unit,
      ← e.hom.naturality_assoc,Iso.hom_inv_id_app,Category.comp_id]

def transportBalanceIso : T.transportBalance e ≅ T :=
  isoMk e (by
    intro b a m
    simp [transportBalance])
end CatLib.BalancedBifunctor
