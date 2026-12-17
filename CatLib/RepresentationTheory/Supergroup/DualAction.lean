/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:21:24 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.RepTensor
public import CatLib.RepresentationTheory.OrientedBrauer.DualIso

/-! # Contragredient actions on representation spaces

The action on a chosen dual is characterized by invariance of
evaluation. This characterization proves compatibility with every
morphism of coefficient algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem dual_unique {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y Z : C} [p : ExactPairing X Y] (i : X ≅ X) (j l : Z ⟶ Y)
    (h : (j ⊗ₘ i.hom) ≫ ε_ X Y = (l ⊗ₘ i.hom) ≫ ε_ X Y) : j = l := by
  let : HasRightDual X := { rightDual := Y, exact := p }
  have eq (f : Z ⟶ Y) :
      f ▷ X ≫ ε_ X Y = (𝟙 Z ⊗ₘ i.inv) ≫ (f ⊗ₘ i.hom) ≫ ε_ X Y := by
    rw [tensorHom_comp_tensorHom_assoc, i.inv_hom_id, Category.id_comp, tensorHom_id]
  apply (cancel_mono (λ_ Y).inv).mp
  erw [← tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) j,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) l,
    eq, eq l, h]

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {G : CommMon C ⥤ GrpCat.{v}} {A : CommMon C}

theorem product_comp {X Y Z U V W : C} (f : (free A).obj X ⟶ (free A).obj Y)
    (g : (free A).obj U ⟶ (free A).obj V)
    (h : (free A).obj Y ⟶ (free A).obj Z) (l : (free A).obj V ⟶ (free A).obj W) :
    product f g ≫ product h l = product (f ≫ h) (g ≫ l) := by
  rw [product, product, product, Category.assoc, Category.assoc,
    μ_δ_assoc, tensorHom_comp_tensorHom_assoc]

theorem product_map (A : CommMon C) {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    product ((free A).map f) ((free A).map g) = (free A).map (f ⊗ₘ g) := by
  rw [product, μ_natural, δ_μ_assoc]

namespace Rep
variable (P : Rep G) (Y : C) [ExactPairing P.V Y]

/-- Contraction of the second argument by an automorphism is injective
as a map from morphisms into the chosen dual. -/
theorem eq_of_evaluation (A : CommMon C) (g : G.obj A) {Z : C}
    (j l : (free A).obj Z ⟶ (free A).obj Y)
    (h : product j (P.act A g) ≫ (free A).map (ε_ P.V Y) =
      product l (P.act A g) ≫ (free A).map (ε_ P.V Y)) : j = l := by
  let := mapExactPairing (free A) P.V Y
  apply dual_unique (P.action A g).asIso j l
  have eq := congrArg (fun m => μ (free A) Z P.V ≫ m ≫ η (free A)) h
  simp only [Category.assoc, μ_product_assoc] at eq
  exact eq

theorem exists_dual_action (A : CommMon C) (g : G.obj A) :
    ∃ j : (free A).obj Y ⟶ (free A).obj Y,
      (free A).map (η_ P.V Y) ≫ product (P.act A g) j = (free A).map (η_ P.V Y) ∧
      product j (P.act A g) ≫ (free A).map (ε_ P.V Y) = (free A).map (ε_ P.V Y) := by
  let := mapExactPairing (free A) P.V Y
  obtain ⟨j,h,e⟩ := OrientedBrauer.dualIso (Y := (free A).obj Y) (Y' := (free A).obj Y)
    (P.action A g).asIso
  refine ⟨j.hom, ?_, ?_⟩
  · apply (cancel_epi (ε (free A))).mp
    have t := congrArg (fun m => m ≫ μ (free A) P.V Y) h
    change ((ε _ ≫ _ ≫ δ _ _ _) ≫ _) ≫ _ = (ε _ ≫ _ ≫ δ _ _ _) ≫ _ at t
    simp only [Category.assoc, δ_μ, Category.comp_id] at t
    exact t
  · apply (cancel_epi (μ (free A) Y P.V)).mp
    apply (cancel_mono (η (free A))).mp
    rw [Category.assoc, Category.assoc, μ_product_assoc, Category.assoc]
    exact e

/-- The contragredient matrix. -/
def dualAct (A : CommMon C) (g : G.obj A) :
    (free A).obj Y ⟶ (free A).obj Y := (P.exists_dual_action Y A g).choose

theorem dualAct_cup (A : CommMon C) (g : G.obj A) :
    (free A).map (η_ P.V Y) ≫ product (P.act A g) (P.dualAct Y A g) =
      (free A).map (η_ P.V Y) := (P.exists_dual_action Y A g).choose_spec.1

theorem dualAct_cap (A : CommMon C) (g : G.obj A) :
    product (P.dualAct Y A g) (P.act A g) ≫ (free A).map (ε_ P.V Y) =
      (free A).map (ε_ P.V Y) := (P.exists_dual_action Y A g).choose_spec.2

/-- The contragredient representation on a prescribed dual. -/
def contragredient : Rep G where
  V := Y
  act := P.dualAct Y
  one A := by
    apply P.eq_of_evaluation Y A 1
    rw [P.dualAct_cap, P.one, product, id_tensorHom_id, Category.id_comp, δ_μ, Category.id_comp]
  mul A g h := by
    apply P.eq_of_evaluation Y A (g*h)
    rw [P.dualAct_cap, P.mul, ← product_comp, Category.assoc, P.dualAct_cap, P.dualAct_cap]
  natural {A B} u g := by
    apply P.eq_of_evaluation Y B (G.map u g)
    rw [P.dualAct_cap, ← P.natural, ← change_product,
      ← change_map u (ε_ P.V Y), ← change_comp, P.dualAct_cap]

end Rep
end CatLib.Supergroup
