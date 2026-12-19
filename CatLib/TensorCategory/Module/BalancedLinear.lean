/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:51:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Pointwise linear structure on balanced transformations -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
set_option maxHeartbeats 650000
universe v
variable {A B M V : Type*} [Category* A] [Category* B] [Category* M] [Category* V]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A M]
set_option backward.isDefEq.respectTransparency false

variable [Preadditive V]

/-- The balancing equations define an additive subgroup of transformations. -/
def homSubgroup (F G : BalancedBifunctor A B M V) : AddSubgroup (F.toFunctor ⟶ G.toFunctor) where
  carrier := {α | ∀ b a m, (F.balance b a m).hom ≫ α.app (b,a ⊙ₗ m) =
    α.app (b ⊙ᵣ a,m) ≫ (G.balance b a m).hom}
  zero_mem' := by intro b a m; simp
  add_mem' {α β} h g b a m := by
    simp only [NatTrans.app_add,Preadditive.comp_add,Preadditive.add_comp,h b a m,g b a m]
  neg_mem' {α} h b a m := by
    simp only [NatTrans.app_neg,Preadditive.comp_neg,Preadditive.neg_comp,h b a m]

def homSubgroupEquiv (F G : BalancedBifunctor A B M V) : (F ⟶ G) ≃ homSubgroup F G where
  toFun f := ⟨f.hom,f.comm⟩
  invFun f := ⟨f.val,f.property⟩

instance : Preadditive (BalancedBifunctor A B M V) where
  homGroup F G := (homSubgroupEquiv F G).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance forget_additive : (forget (C := A) (M := B) (N := M) (E := V)).Additive where
  map_add := by intros; rfl

variable (k : Type*) [Semiring k] [Linear k V]

instance : Linear k (BalancedBifunctor A B M V) where
  homModule F G := by
    letI : SMul k (F ⟶ G) := ⟨fun r f => ⟨r • f.hom,fun b a m => by
      change _ ≫ (r • f.hom.app _) = (r • f.hom.app _) ≫ _
      rw [Linear.comp_smul,Linear.smul_comp,f.comm]⟩⟩
    exact Function.Injective.module k (forget.mapAddHom (X := F) (Y := G))
      forget.map_injective fun _ _ => rfl
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance forget_linear : (forget (C := A) (M := B) (N := M) (E := V)).Linear k where
  map_smul := by intros; rfl
end CatLib.BalancedBifunctor
