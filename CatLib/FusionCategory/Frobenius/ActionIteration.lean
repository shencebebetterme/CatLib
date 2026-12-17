/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:56:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalModule
public import CatLib.FusionCategory.Frobenius.PartialTraceEstimate

/-! # Tensor products of the diagonal actions

The two actions on the diagonal object compose to the action of the
product in reversed order. The comparison uses the tensorator of the
Deligne functor, not a braiding of the underlying category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "B" => obj k T
local notation "H" => pair k T
variable {X Y U V : C}

/-- Combine two pairs into the pair of the reversed product. -/
def join (U V : C) : H U ⊗ H V ⟶ H (V ⊗ U) :=
  μ (J) ((Uᘁ : C), mop U) ((Vᘁ : C), mop V) ≫
    (J).map ((rightDualTensorIso V U).inv ×ₘ (𝟙 (V ⊗ U)).mop)

theorem action_restrict (U : C) (f : (J).obj (X, mop Y) ⟶ B) :
    H U ◁ f ≫ action k T U =
      μ (J) ((Uᘁ : C), mop U) (X, mop Y) ≫ actOn k T U f := by
  rw [actOn, μ_δ_assoc]

theorem actOn_tensor (U V : C) (f : (J).obj (X, mop Y) ⟶ B) :
    actOn k T U (actOn k T V f) =
      (J).map ((((α_ (Uᘁ : C) (Vᘁ : C) X).inv ≫ (rightDualTensorIso V U).inv ▷ X)) ×ₘ
        (α_ Y V U).hom.mop) ≫ actOn k T (V ⊗ U) f := by
  apply (evaluate k T ((Uᘁ : C) ⊗ ((Vᘁ : C) ⊗ X)) ((Y ⊗ V) ⊗ U)).injective
  rw [evaluate_actOn, evaluate_actOn, evaluate_natural, evaluate_actOn, nestedEvaluation_tensor]

theorem action_tensor (U V : C) :
    H U ◁ action k T V ≫ action k T U =
      (α_ (H U) (H V) B).inv ≫ join k T U V ▷ B ≫ action k T (V ⊗ U) := by
  rw [Iso.eq_inv_comp]
  apply left_ext k T
  intro i
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, action_restrict k T V,
    whiskerLeft_comp, Category.assoc, action_restrict, whisker_exchange_assoc, action_restrict]
  erw [← Functor.LaxMonoidal.associativity_assoc (J) ((Uᘁ : C), mop U) ((Vᘁ : C), mop V)
      ((i.repᘁ : C), mop i.rep), join, comp_whiskerRight, Category.assoc,
    μ_natural_left_assoc]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  rw [actOn_tensor, ← CategoryTheory.Functor.map_comp_assoc]
  congr 2
  apply Prod.hom_ext
  · change (α_ (Uᘁ : C) (Vᘁ : C) (i.repᘁ : C)).hom ≫ (α_ _ _ _).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  · change ((α_ i.rep V U).inv ≫ (α_ _ _ _).hom).mop = (i.rep ◁ 𝟙 (V ⊗ U)).mop
    rw [Iso.inv_hom_id, whiskerLeft_id]

/-- The left-associated positive tensor powers, indexed from one copy. -/
def power {A : Type*} [Category* A] [MonoidalCategory A] (U : A) : ℕ → A
  | 0 => U
  | n + 1 => power U n ⊗ U

/-- Regroup `n+1` acting pairs, leaving the final word in place. -/
def collect (U : C) (W : E) : ∀ n, actionWord (H U) W (n+1) ⟶ H (power U n) ⊗ W
  | 0 => 𝟙 _
  | n + 1 => H U ◁ collect U W n ≫ (α_ (H U) (H (power U n)) W).inv ≫
      join k T U (power U n) ▷ W

theorem iteratedAction_eq (U : C) {W : E} (q : W ⟶ B) (n : ℕ) :
    iteratedAction (action k T U) q (n+1) =
      collect k T U W n ≫ H (power U n) ◁ q ≫ action k T (power U n) := by
  induction n with
  | zero => rw [collect, Category.id_comp]; rfl
  | succ n ih =>
    rw [iteratedAction, ih, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
      Category.assoc, action_tensor, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, collect, Category.assoc, Category.assoc]
    rfl

/-- The finite expansion of an iterate needed in Lemma 8.2. Only
the coefficient maps depend on the chosen decomposition. -/
theorem iteratedAction_sum (U : C) {W : E} (q : W ⟶ B) (i : B ⟶ W) (n : ℕ)
    {I : Type*} [Fintype I] (S : I → C)
    (b : ∀ j, S j ⟶ power U n) (a : ∀ j, power U n ⟶ S j)
    (h : ∑ j, a j ≫ b j = 𝟙 (power U n)) :
    iteratedAction (action k T U) q (n+1) ≫ i =
      ∑ j, (collect k T U W n ≫ (J).map ((b j)ᘁ ×ₘ (a j).mop) ▷ W) ≫
        H (S j) ◁ q ≫ action k T (S j) ≫ i := by
  rw [iteratedAction_eq, ← action_sum k T _ S b a h, Preadditive.comp_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [whisker_exchange_assoc]
  simp only [Category.assoc]

end CatLib.Frobenius.DiagonalObject
