/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:35:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import CatLib.CategoryTheory.Linear.Generators.Free

/-! # Balanced transformations over a family of free generators -/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.Free
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I C M N D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {U : I → M} {B H : BalancedBifunctor C M N D}

abbrev orbit (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalRightAction C M]
    (U : I → M) (i : I) := MonoidalRightAction.actionLeft C (U i)

variable (u : ∀ i, B.second (U i) ⟶ H.second (U i))

def shift (i : I) (a : C) (n : N) :
    B.toFunctor.obj (U i ⊙ᵣ a,n) ⟶ H.toFunctor.obj (U i ⊙ᵣ a,n) :=
  (B.balance (U i) a n).hom ≫ (u i).app (a ⊙ₗ n) ≫ (H.balance (U i) a n).inv

@[reassoc] theorem shift_nat (i : I) {a b : C} {n p : N} (f : a ⟶ b) (g : n ⟶ p) :
    B.toFunctor.map ((U i ⊴ᵣ f) ×ₘ g) ≫ shift u i b p =
      shift u i a n ≫ H.toFunctor.map ((U i ⊴ᵣ f) ×ₘ g) := by
  have h := B.naturality (𝟙 (U i)) f g
  have t := H.naturality (𝟙 (U i)) f g
  rw [MonoidalRightAction.id_actionHom] at h t
  have v : B.toFunctor.map (𝟙 (U i) ×ₘ (f ⊙ₗₘ g)) ≫ (u i).app (b ⊙ₗ p) =
      (u i).app (a ⊙ₗ n) ≫ H.toFunctor.map (𝟙 (U i) ×ₘ (f ⊙ₗₘ g)) :=
    (u i).naturality (f ⊙ₗₘ g)
  apply (cancel_mono (H.balance (U i) b p).hom).mp
  simp only [shift,assoc,Iso.inv_hom_id,comp_id,t,Iso.inv_hom_id_assoc]
  rw [← assoc,h,assoc,v]

def slice (n : N) (i : I) : orbit C U i ⋙ B.first n ⟶ orbit C U i ⋙ H.first n where
  app a := shift u i a n
  naturality _ _ f := shift_nat u i f (𝟙 n)

theorem shift_assoc (i : I) (a b : C) (n : N) :
    (B.balance (U i ⊙ᵣ a) b n).hom ≫ shift u i a (b ⊙ₗ n) =
      B.toFunctor.map ((αᵣ (U i) a b).inv ×ₘ 𝟙 n) ≫ shift u i (a ⊗ b) n ≫
        H.toFunctor.map ((αᵣ (U i) a b).hom ×ₘ 𝟙 n) ≫ (H.balance (U i ⊙ᵣ a) b n).hom := by
  apply (cancel_epi ((B.first n).map (αᵣ (U i) a b).hom)).mp
  apply (cancel_mono (H.balance (U i) a (b ⊙ₗ n)).hom).mp
  have v := (u i).naturality (αₗ a b n).hom
  simp only [shift,assoc,Iso.inv_hom_id,comp_id]
  erw [← CategoryTheory.Functor.map_comp_assoc (B.first n) (αᵣ (U i) a b).hom,
    Iso.hom_inv_id,(B.first n).map_id,id_comp]
  have e := B.associativity (U i) a b n
  have t := H.associativity (U i) a b n
  rw [t,Iso.inv_hom_id_assoc]
  erw [← assoc (B.balance (U i ⊙ᵣ a) b n).hom,← assoc,e,assoc,v]
  rfl

end CatLib.BalancedBifunctor.Free
