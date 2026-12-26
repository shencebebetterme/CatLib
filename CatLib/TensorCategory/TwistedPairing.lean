/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balancing
public import CatLib.TensorCategory.Ribbon
public import CatLib.TensorCategory.PivotalOfDuals
public import CatLib.TensorCategory.Pivotal.Ribbon

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # The left duality of a twist and the Drinfeld morphism -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Precomposing the Drinfeld morphism with an automorphism `t` of `X` gives the comparison of
the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a right dual of `Xᘁ` by the
braiding and `t`. -/
theorem comp_drinfeldMorphism_eq_rightDualIso_hom (X : C) (t : X ≅ X) :
    t.hom ≫ (drinfeldIso X).hom =
      (rightDualIso (Pivotal.twistedSwap X (Xᘁ : C) t) HasRightDual.exact).hom := by
  have h : @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (Pivotal.twistedSwap X (Xᘁ : C) t) =
      t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := rfl
  rw [drinfeldIso_hom]
  dsimp only [rightDualIso, rightAdjointMate]
  rw [h]
  simp only [comp_whiskerRight, Category.assoc, id_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ (t.hom ▷ 𝟙_ C ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          t.hom ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C)ᘁ : C))) ⊗≫
          (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The composite `u_X ∘ θ_X` of an automorphism of the identity functor and the Drinfeld
morphism is the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a
right dual of `Xᘁ` by the pairing twisted by `θ`. -/
theorem twist_comp_drinfeldMorphism (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    θ.hom.app X ≫ (drinfeldIso X).hom =
      (ChosenPivotal.isoOfLeftDualPairing (twistedPairing θ X)).hom :=
  comp_drinfeldMorphism_eq_rightDualIso_hom X (θ.app X)

end CatLib.TensorCategory

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Compatibility with the tensor product of the isomorphisms `X ≅ Xᘁᘁ` of three left-duality
pairings, of `X ⊗ Y`, of `X` and of `Y`: when the pairing of `X ⊗ Y` is the tensor product of
the pairings of `Y` and `X` under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the
isomorphism of `X ⊗ Y` is the tensor product of the isomorphisms of `X` and `Y`, through the
canonical comparison of double duals. -/
theorem isoOfLeftDualPairing_tensor_of_evaluation {X Y : C}
    (pXY : ExactPairing ((X ⊗ Y)ᘁ : C) (X ⊗ Y)) (pX : ExactPairing (Xᘁ : C) X)
    (pY : ExactPairing (Yᘁ : C) Y)
    (ht : (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
          @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) pXY =
        @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX)) :
    (isoOfLeftDualPairing pXY).hom ≫ (doubleDualTensor X Y).inv =
      (isoOfLeftDualPairing pX).hom ⊗ₘ (isoOfLeftDualPairing pY).hom := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C) ⊗ (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C))
  have hL : ((isoOfLeftDualPairing pXY).hom ≫ (doubleDualTensor X Y).inv) ▷
        ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX) := by
    rw [← ht]
    dsimp only [doubleDual, doubleDualTensor, dualIso, Iso.trans_inv, Iso.symm_inv, rightDualTensorIso]
    simp only [comp_whiskerRight, Category.assoc]
    rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
      ← Category.assoc, ← whisker_exchange, Category.assoc, isoOfLeftDualPairing_hom_evaluation]
  rw [hL]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing pX).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [ExactPairing.tensor_evaluation, tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (isoOfLeftDualPairing pX).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C) ≫
            ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing pX).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      monoidal
    _ = _ := by
      rw [isoOfLeftDualPairing_hom_evaluation, isoOfLeftDualPairing_hom_evaluation]
      rfl

end CatLib.ChosenPivotal

namespace CatLib.TensorCategory

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An automorphism `θ` of the identity functor is a twist as soon as the composite `u ∘ θ`
with the Drinfeld morphism is compatible with the tensor product, through the canonical
comparison of double duals. -/
theorem isTwist_of_comp_drinfeldMorphism_tensor (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X Y : C,
      (θ.hom.app (X ⊗ Y) ≫ (drinfeldIso (X ⊗ Y)).hom) ≫ (doubleDualTensor X Y).inv =
        (θ.hom.app X ≫ (drinfeldIso X).hom) ⊗ₘ (θ.hom.app Y ≫ (drinfeldIso Y).hom)) :
    IsTwist θ := by
  let p := PivotalStructure.ofComponents (fun X => θ.app X ≪≫ drinfeldIso X)
    (fun {X Y} f => (θ ≪≫ FusionCenter.drinfeldNatIso C).hom.naturality f) hθ
  have e : (FusionCenter.pivotalBraidingTwist p).θ = θ := by
    change (θ ≪≫ FusionCenter.drinfeldNatIso C) ≪≫ (FusionCenter.drinfeldNatIso C).symm = θ
    simp
  exact e ▸ (FusionCenter.pivotalBraidingTwist p).tensor

end Twist

end CatLib.TensorCategory
