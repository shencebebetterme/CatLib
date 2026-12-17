/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:46:47 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Square

/-! # Pasting equivariant comparisons of relative tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (J : P ⟶ P')
    (H : M' ⟶ M'') (K : N' ⟶ N'') (L : P' ⟶ P'')

namespace TensorSquare

/-- The identity square on the exterior product. -/
def identity : TensorSquare T T (𝟙 M) (𝟙 N) (𝟙 P) where
  app _ _ := Iso.refl _
  naturality a b := (Category.comp_id _).trans (Category.id_comp _).symm
  left A m n := by
    change 𝟙 _ ≫ (T.outer.leftIso A m n).hom ≫ 𝟙 _ = A ⊴ₗ 𝟙 _ ≫
      (T.outer.leftIso A m n).hom ≫ T.tensor.obj.toFunctor.map (𝟙 _)
    erw [T.tensor.obj.toFunctor.map_id (A ⊙ₗ m,n)]
    simp
  right Y m n := by
    change 𝟙 _ ≫ (T.outer.rightIso m n Y).hom ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ Y ≫
      (T.outer.rightIso m n Y).hom ≫ T.tensor.obj.toFunctor.map (𝟙 _)
    erw [T.tensor.obj.toFunctor.map_id (m,n ⊙ᵣ Y)]
    simp

variable {T S U F G H K J L}

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "y" m:max n:max => S.tensor.obj.toFunctor.obj (m,n)
local notation "f₁" => F.obj.toFunctor
local notation "g₁" => G.obj.toFunctor
local notation "j₁" => J.obj.toFunctor
local notation "Fm" m:max => F.obj.toFunctor.obj m
local notation "Gn" n:max => G.obj.toFunctor.obj n

local notation "f₂" => H.obj.toFunctor
local notation "g₂" => K.obj.toFunctor
local notation "j₂" => L.obj.toFunctor

/-- Paste two comparisons along the middle relative product. -/
def comp (d : TensorSquare T S F G J) (e : TensorSquare S U H K L) :
    TensorSquare T U (F ≫ H) (G ≫ K) (J ≫ L) where
  app m n := (j₂).mapIso (d.app m n) ≪≫ e.app (Fm m) (Gn n)
  naturality {m m' n n'} a b := by
    change (j₂).map ((j₁).map _) ≫ (j₂).map (d.app m' n').hom ≫ _ =
      ((j₂).map (d.app m n).hom ≫ _) ≫ _
    rw [← (j₂).map_comp_assoc, d.naturality, (j₂).map_comp, Category.assoc, e.naturality,
      Category.assoc]
    rfl
  left A m n := by
    change (μₗ j₂ A _ ≫ (j₂).map (μₗ j₁ A _)) ≫ (j₂).map ((j₁).map _) ≫
      (j₂).map (d.app (A ⊙ₗ m) n).hom ≫ _ =
      A ⊴ₗ ((j₂).map (d.app m n).hom ≫ _) ≫ _ ≫
        U.tensor.obj.toFunctor.map ((μₗ f₂ A _ ≫ (f₂).map (μₗ f₁ A m)) ×ₘ 𝟙 _)
    erw [Category.assoc, ← (j₂).map_comp_assoc, ← (j₂).map_comp_assoc,
      Category.assoc, d.left, (j₂).map_comp, (j₂).map_comp, Category.assoc, Category.assoc,
      e.naturality, (g₂).map_id, ← μₗ_naturality_right_assoc,
      reassoc_of% e.left, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← U.tensor.obj.toFunctor.map_comp]
    simp only [prod_comp, Category.id_comp]
    rfl
  right Y m n := by
    change (μₗ j₂ (mop Y) _ ≫ (j₂).map (μₗ j₁ (mop Y) _)) ≫ (j₂).map ((j₁).map _) ≫
      (j₂).map (d.app m (n ⊙ᵣ Y)).hom ≫ _ =
      ((j₂).map (d.app m n).hom ≫ _) ⊵ᵣ Y ≫ _ ≫
        U.tensor.obj.toFunctor.map (𝟙 _ ×ₘ (μₗ g₂ (mop Y) _ ≫ (g₂).map (μₗ g₁ (mop Y) n)))
    erw [Category.assoc, ← (j₂).map_comp_assoc, ← (j₂).map_comp_assoc,
      Category.assoc, d.right, (j₂).map_comp, (j₂).map_comp, Category.assoc, Category.assoc,
      e.naturality, (f₂).map_id, ← μₗ_naturality_right_assoc (j₂) (mop Y),
      reassoc_of% e.right, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← U.tensor.obj.toFunctor.map_comp]
    simp only [prod_comp, Category.id_comp]
    rfl

/-- A comparison of the two lifts of the same exterior functors. -/
def iso {J' : P ⟶ P'} (d : TensorSquare T S F G J) (e : TensorSquare T S F G J')
    (a : J.obj.toFunctor ≅ J'.obj.toFunctor)
    (ha : ∀ m n, a.hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫ (e.app m n).hom =
      (d.app m n).hom) : J ≅ J' := by
  have h (m : M.carrier) (n : N.carrier) :
      a.hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫ (e.app m n).hom =
        (d.app m n).hom ≫ S.tensor.obj.toFunctor.map
          (𝟙 (Fm m,Gn n)) := by
    rw [ha]
    exact ((congrArg ((d.app m n).hom ≫ ·) (S.tensor.obj.toFunctor.map_id _)).trans
      (Category.comp_id _)).symm
  exact ObjectProperty.isoMk _ (BimoduleFunctor.isoMk a
    (d.left_comm e (𝟙 F) (𝟙 G) a.hom h) (d.right_comm e (𝟙 F) (𝟙 G) a.hom h))

end TensorSquare

end CatLib.FiniteSemisimpleBimoduleCategory
