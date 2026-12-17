/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:53:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedComposition
public import CatLib.TensorCategory.Module.TranslationDescent

/-!
# Outer actions on contractions

An arrow `B(m,n) ⟶ B(p,q)` represented by `f : m ⟶ p · d` and
`g : d · n ⟶ q` can be acted on from the left or the right. The formulas
below express the result as a contraction through the same `d`, with
the appropriate bimodule interchange on one leg.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    {m p r : M} {n q s : N} (d : D) (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q)

variable (B) in
theorem contract_eq :
    B.contract d f g = (B.first n).map f ≫ (B.balance p d n).hom ≫ (B.second p).map g := rfl

variable (B) in
@[reassoc] theorem map_exchange (a : m ⟶ p) (b : n ⟶ q) :
    (B.second m).map b ≫ (B.first q).map a =
      (B.first n).map a ≫ (B.second p).map b := by
  change B.toFunctor.map (𝟙 m ×ₘ b) ≫ B.toFunctor.map (a ×ₘ 𝟙 q) =
    B.toFunctor.map (a ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ b)
  simp [← B.toFunctor.map_comp]

variable (B) in
@[reassoc] theorem map_contract (a : r ⟶ m) (b : s ⟶ n) :
    B.toFunctor.map (a ×ₘ b) ≫ B.contract d f g =
      B.contract d (a ≫ f) (d ⊴ₗ b ≫ g) := by
  have eq : B.toFunctor.map (a ×ₘ b) = (B.first s).map a ≫ (B.second m).map b := by
    change _ = B.toFunctor.map (a ×ₘ 𝟙 s) ≫ B.toFunctor.map (𝟙 m ×ₘ b)
    simp [← B.toFunctor.map_comp]
  have h : (B.second (p ⊙ᵣ d)).map b ≫ (B.balance p d n).hom =
      (B.balance p d s).hom ≫ (B.second p).map (d ⊴ₗ b) := B.balance_second p d b
  erw [eq, contract_eq, contract_eq, Category.assoc, map_exchange_assoc, reassoc_of% h,
    (B.first s).map_comp, (B.second p).map_comp, Category.assoc]
  rfl

variable (B) in
@[reassoc] theorem contract_map (a : p ⟶ r) (b : q ⟶ s) :
    B.contract d f g ≫ B.toFunctor.map (a ×ₘ b) =
      B.contract d (f ≫ a ⊵ᵣ d) (g ≫ b) := by
  have eq : B.toFunctor.map (a ×ₘ b) = (B.first q).map a ≫ (B.second r).map b := by
    change _ = B.toFunctor.map (a ×ₘ 𝟙 q) ≫ B.toFunctor.map (𝟙 r ×ₘ b)
    simp [← B.toFunctor.map_comp]
  have h : (B.balance p d n).hom ≫ (B.first (d ⊙ₗ n)).map a =
      (B.first n).map (a ⊵ᵣ d) ≫ (B.balance r d n).hom := B.balance_first a d n
  erw [eq, contract_eq, contract_eq, Category.assoc, Category.assoc, map_exchange_assoc,
    reassoc_of% h, (B.first n).map_comp, (B.second r).map_comp, Category.assoc]
  rfl

namespace OuterActions
/-- Left action on a contraction, using `X · (p · d) ≅ (X · p) · d`. -/
@[reassoc] theorem left_contract (X : C) :
    X ⊴ₗ B.contract d f g ≫ (A.leftIso X p q).hom =
      (A.leftIso X m n).hom ≫ B.contract d (X ⊴ₗ f ≫ μₗ (actionRight M d) X p) g := by
  let := A.leftLinear n
  have h : X ⊴ₗ (B.second p).map g ≫ (A.leftIso X p q).hom =
      (A.leftIso X p (d ⊙ₗ n)).hom ≫ (B.second (X ⊙ₗ p)).map g := A.left_naturality X p g
  have w : X ⊴ₗ (B.balance p d n).hom ≫ (A.leftIso X p (d ⊙ₗ n)).hom =
      (A.leftIso X (p ⊙ᵣ d) n).hom ≫ (B.first n).map (μₗ (actionRight M d) X p) ≫
        (B.balance (X ⊙ₗ p) d n).hom := (A.balance_left X p d n).symm
  have a : X ⊴ₗ (B.first n).map f ≫ (A.leftIso X (p ⊙ᵣ d) n).hom =
      (A.leftIso X m n).hom ≫ (B.first n).map (X ⊴ₗ f) := μₗ_naturality_right _ X f
  simp only [contract_eq, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    h, reassoc_of% w, (B.first n).map_comp]
  erw [reassoc_of% a]
  rfl

/-- Right action on a contraction, using `d · (n · Y) ≅ (d · n) · Y`. -/
@[reassoc] theorem right_contract (Y : E) :
    B.contract d f g ⊵ᵣ Y ≫ (A.rightIso p q Y).hom =
      (A.rightIso m n Y).hom ≫ B.contract d f (μₗ (actionRight N Y) d n ≫ g ⊵ᵣ Y) := by
  let := A.rightLinear p
  have h : (B.second p).map g ⊵ᵣ Y ≫ (A.rightIso p q Y).hom =
      (A.rightIso p (d ⊙ₗ n) Y).hom ≫ (B.second p).map (g ⊵ᵣ Y) := μᵣ_naturality_left _ g Y
  have w : (B.balance p d n).hom ⊵ᵣ Y ≫ (A.rightIso p (d ⊙ₗ n) Y).hom =
      (A.rightIso (p ⊙ᵣ d) n Y).hom ≫ (B.balance p d (n ⊙ᵣ Y)).hom ≫
        (B.second p).map (μₗ (actionRight N Y) d n) := (A.balance_right p d n Y).symm
  have a : (B.first n).map f ⊵ᵣ Y ≫ (A.rightIso (p ⊙ᵣ d) n Y).hom =
      (A.rightIso m n Y).hom ≫ (B.first (n ⊙ᵣ Y)).map f := A.right_naturality f n Y
  simp only [contract_eq, comp_actionHomLeft, Category.assoc, h, reassoc_of% w,
    (B.second p).map_comp]
  erw [reassoc_of% a]
  rfl

end OuterActions
end CatLib.BalancedBifunctor
