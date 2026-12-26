/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Pivotal.Ribbon
public import Canon.Lemmas.TensorCat.DrinfeldMorphism

@[expose] public section
/-! # The left duality of a twist and the Drinfeld morphism -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Precomposing the Drinfeld morphism with an automorphism `t` of `X` gives the comparison of
the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a right dual of `Xᘁ` by the
braiding and `t`. -/
theorem comp_drinfeldMorphism_eq_rightDualIso_hom (X : C) (t : X ≅ X) :
    t.hom ≫ drinfeldMorphism X =
      (rightDualIso (Pivotal.twistedSwap X (Xᘁ : C) t) HasRightDual.exact).hom := by
  have h : @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (Pivotal.twistedSwap X (Xᘁ : C) t) =
      t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := rfl
  dsimp only [drinfeldMorphism, rightDualIso, rightAdjointMate]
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
    θ.hom.app X ≫ drinfeldMorphism X =
      (PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X)).hom :=
  comp_drinfeldMorphism_eq_rightDualIso_hom X (θ.app X)

end TensorCat

namespace CategoryTheory

namespace PivotalCategoryB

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
    (isoOfLeftDualPairing pXY).hom ≫ doubleDualTensorHom X Y =
      (isoOfLeftDualPairing pX).hom ⊗ₘ (isoOfLeftDualPairing pY).hom := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C) ⊗ (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C))
  have hL : ((isoOfLeftDualPairing pXY).hom ≫ doubleDualTensorHom X Y) ▷
        ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX) := by
    rw [← ht]
    dsimp only [doubleDualTensorHom, rightDualTensorIso]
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

end PivotalCategoryB

/-- The canonical comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals is an isomorphism. -/
instance isIso_doubleDualTensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y : C) : IsIso (doubleDualTensorHom X Y) := by
  have h : IsIso (rightAdjointMate (rightDualTensorIso X Y).inv) :=
    ⟨rightAdjointMate (rightDualTensorIso X Y).hom, by
      rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id], by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩
  unfold doubleDualTensorHom
  infer_instance

end CategoryTheory

namespace TensorCat

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An automorphism `θ` of the identity functor is a twist as soon as the composite `u ∘ θ`
with the Drinfeld morphism is compatible with the tensor product, through the canonical
comparison of double duals. -/
theorem isTwist_of_comp_drinfeldMorphism_tensor (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X Y : C,
      (θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
        (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y)) :
    IsTwist θ := by
  intro X Y
  let tXY : X ⊗ Y ≅ X ⊗ Y := (β_ X Y ≪≫ β_ Y X) ≪≫ (θ.app X ⊗ᵢ θ.app Y)
  have htXY : tXY.hom = Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
    simp [tXY, Pivotal.monodromy]
  have ht : (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
          (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) := by
    have h : Pivotal.rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
          (𝟙 (X ⊗ Y)) =
        @Pivotal.leftMate C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
          (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
            (twistedPairing θ X)) (𝟙 (X ⊗ Y)) :=
      Pivotal.matesAgree_twistedSwap_tensor X (Xᘁ : C) Y (Yᘁ : C) ((X ⊗ Y)ᘁ : C) (θ.app X)
        (θ.app Y) tXY htXY
    have h' := @Pivotal.leftMate_evaluation C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
      ((Yᘁ : C) ⊗ (Xᘁ : C)) (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY)
      (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
        (twistedPairing θ X)) (𝟙 (X ⊗ Y))
    rw [id_whiskerRight, Category.id_comp] at h'
    rw [← h', ← h]
    rfl
  have key : tXY.hom ≫ drinfeldMorphism (X ⊗ Y) =
      θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y) := by
    rw [← cancel_mono (doubleDualTensorHom X Y), hθ X Y,
      comp_drinfeldMorphism_eq_rightDualIso_hom (X ⊗ Y) tXY, twist_comp_drinfeldMorphism,
      twist_comp_drinfeldMorphism]
    exact PivotalCategoryB.isoOfLeftDualPairing_tensor_of_evaluation
      (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY) (twistedPairing θ X) (twistedPairing θ Y)
      ht
  rw [← (cancel_mono (drinfeldMorphism (X ⊗ Y))).1 key, htXY]
  simp [Pivotal.monodromy]

end Twist

end TensorCat
