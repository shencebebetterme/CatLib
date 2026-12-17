/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:29:00 +08:00
-/
module

public import CatLib.FusionCategory.Center.Pivotal

/-! # Associativity of the tensor comparison for the double right dual

The associator transposes to the associator in reverse order for the tensor
pairings. Comparing with the chosen right duals and applying this twice
gives the coherence law without requiring a pivotal structure.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Radford
open FusionCenter

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem mateFromCap {X Y : C} (p : HasRightDual X) (q : HasRightDual Y)
    (f : X ⟶ Y) (g : q.rightDual ⟶ p.rightDual)
    (h : g ▷ X ≫ p.exact.evaluation' = q.rightDual ◁ f ≫ q.exact.evaluation') :
    @rightAdjointMate C _ _ X Y p q f = g := by
  let E := @tensorRightHomEquiv C _ _ q.rightDual X p.rightDual (𝟙_ C) p.exact
  apply (cancel_mono (λ_ p.rightDual).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y p q f).symm.trans
    ((congrArg E h.symm).trans
      (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X q.rightDual p g))

@[instance_reducible] private def pair {X Y : C} (p : HasRightDual X) (q : HasRightDual Y) : HasRightDual (X ⊗ Y) :=
  @hasRightDualTensor C _ _ X Y p q

private theorem mateAssoc {X Y Z : C} (p : HasRightDual X) (q : HasRightDual Y)
    (r : HasRightDual Z) :
    @rightAdjointMate C _ _ _ _ (pair (pair p q) r) (pair p (pair q r)) (α_ X Y Z).hom =
      (α_ r.rightDual q.rightDual p.rightDual).hom := by
  apply mateFromCap (pair (pair p q) r) (pair p (pair q r))
  have cap {A B : C} (a : HasRightDual A) (b : HasRightDual B) :
      (pair a b).exact.evaluation' =
        𝟙 ((b.rightDual ⊗ a.rightDual) ⊗ A ⊗ B) ⊗≫
          b.rightDual ◁ (a.exact.evaluation' ▷ B) ⊗≫ b.exact.evaluation' := rfl
  simp only [cap]
  monoidal

variable [RightRigidCategory C]

@[instance_reducible] private def chosen (X : C) : HasRightDual X := RightRigidCategory.rightDual X

private theorem tensorComparison {X Y : C} (p : HasRightDual X) (q : HasRightDual Y) :
    (rightDualIso (chosen (X ⊗ Y)).exact (pair p q).exact).hom =
      (rightDualIso (chosen (X ⊗ Y)).exact (pair (chosen X) (chosen Y)).exact).hom ≫
        ((rightDualIso (chosen Y).exact q.exact).hom ⊗ₘ
          (rightDualIso (chosen X).exact p.exact).hom) := by
  have h := @tensorPairing_rightMate C _ _ X X Y Y p (chosen X) q (chosen Y) (𝟙 X) (𝟙 Y)
  rw [id_tensorHom_id] at h
  change @rightAdjointMate C _ _ _ _ (pair p q) (chosen (X ⊗ Y)) (𝟙 (X ⊗ Y)) =
    @rightAdjointMate C _ _ _ _ (pair (chosen X) (chosen Y)) (chosen (X ⊗ Y)) (𝟙 (X ⊗ Y)) ≫
      (@rightAdjointMate C _ _ Y Y q (chosen Y) (𝟙 Y) ⊗ₘ
        @rightAdjointMate C _ _ X X p (chosen X) (𝟙 X))
  rw [← h, ← @comp_rightAdjointMate C _ _ _ _ _ (pair p q) (pair (chosen X) (chosen Y))
    (chosen (X ⊗ Y)), Category.id_comp]

/-- Associativity for the order-reversing comparison of right duals. -/
theorem rightDualTensor_associativity (X Y Z : C) :
    (α_ X Y Z).homᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
      Zᘁ ◁ (rightDualTensorIso X Y).hom =
    (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ Xᘁ ≫
      (α_ Zᘁ Yᘁ Xᘁ).hom := by
  have h := rightMate_with_pairings (chosen _) (pair (pair (chosen X) (chosen Y)) (chosen Z))
    (chosen _) (pair (chosen X) (pair (chosen Y) (chosen Z))) (α_ X Y Z).hom
  rw [mateAssoc, tensorComparison, tensorComparison (chosen X) (pair (chosen Y) (chosen Z)),
    rightDualIso_id, rightDualIso_id, Iso.refl_hom, Iso.refl_hom, id_tensorHom, tensorHom_id,
    Category.assoc] at h
  exact h

private theorem rightDualTensor_inverse (X Y Z : C) :
    (rightDualTensorIso Y Z).inv ▷ Xᘁ ≫ (rightDualTensorIso X (Y ⊗ Z)).inv ≫
      (α_ X Y Z).homᘁ =
    (α_ Zᘁ Yᘁ Xᘁ).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).inv ≫
      (rightDualTensorIso (X ⊗ Y) Z).inv := by
  apply (cancel_mono ((rightDualTensorIso (X ⊗ Y) Z).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).hom)).mp
  simp only [Category.assoc, rightDualTensor_associativity, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, Category.comp_id]

private theorem mateTensor {U V U' V' : C} (f : U ⟶ U') (g : V ⟶ V') :
    (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso U V).inv =
      (rightDualTensorIso U' V').inv ≫ (f ⊗ₘ g)ᘁ := by
  apply (cancel_mono (rightDualTensorIso U V).hom).mp
  simp only [Category.assoc, rightDualTensor_natural, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The canonical tensorator of the double right dual respects associators. -/
theorem doubleDualTensor_associativity (X Y Z : C) :
    let G := doubleDual C
    (doubleDualTensor X Y).hom ▷ G.obj Z ≫ (doubleDualTensor (X ⊗ Y) Z).hom ≫
      G.map (α_ X Y Z).hom =
    (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫ G.obj X ◁ (doubleDualTensor Y Z).hom ≫
      (doubleDualTensor X (Y ⊗ Z)).hom := by
  intro G
  have l := mateTensor (𝟙 (Zᘁ : C)) (rightDualTensorIso X Y).hom
  have r := mateTensor (rightDualTensorIso Y Z).hom (𝟙 (Xᘁ : C))
  simp only [rightAdjointMate_id, tensorHom_id, id_tensorHom] at l r
  have t := congrArg rightAdjointMate (rightDualTensor_associativity X Y Z)
  simp only [comp_rightAdjointMate, Category.assoc] at t
  dsimp only [G, doubleDual, doubleDualTensor, Iso.trans_hom, Iso.symm_hom, dualIso]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (rightAdjointMate _ ▷ _), l, Category.assoc,
    ← Category.assoc (_ ◁ rightAdjointMate _), r, Category.assoc, t,
    ← Category.assoc _ (rightAdjointMate (α_ _ _ _).hom),
    ← Category.assoc _ (_ ≫ rightAdjointMate (α_ _ _ _).hom),
    rightDualTensor_inverse]
  simp only [Category.assoc]

end CatLib.Radford
