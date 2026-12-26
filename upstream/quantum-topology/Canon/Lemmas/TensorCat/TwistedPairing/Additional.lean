/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.TwistedPairing.
-/
module
public import Canon.Lemmas.Pivotal.Ribbon.Additional
public import Canon.Lemmas.TensorCat.TwistedPairing

@[expose] public section
/-! # The left duality of a twist and the Drinfeld morphism -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The inverse of the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is
made a right dual of `Xᘁ` by the braiding: the coevaluation of `X` followed by the inverse
braiding, on the right of `Xᘁᘁ`, and the evaluation of `Xᘁ` on the first two factors. -/
theorem isoOfLeftDualPairing_exactPairing_swap_inv (X : C) :
    (PivotalCategoryB.isoOfLeftDualPairing (exactPairing_swap X (Xᘁ : C))).inv =
      (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom := by
  change (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
    ((Xᘁ : C)ᘁ : C) ◁ (𝟙 (Xᘁ : C) ▷ X) ≫ (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom = _
  simp

/-- The Drinfeld morphism followed by the composite `Xᘁᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⊗ X ⟶ X` of the
coevaluation of `X`, the inverse braiding and the evaluation of `Xᘁ` is the identity of `X`. -/
theorem drinfeldMorphism_hom_inv_id (X : C) :
    drinfeldMorphism X ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫
        ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
          (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom =
      𝟙 X := by
  rw [← isoOfLeftDualPairing_exactPairing_swap_inv, drinfeldMorphism_eq_isoOfLeftDualPairing_hom,
    Iso.hom_inv_id]

/-- The composite `Xᘁᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⊗ X ⟶ X` of the coevaluation of `X`, the inverse braiding
and the evaluation of `Xᘁ`, followed by the Drinfeld morphism, is the identity of `Xᘁᘁ`. -/
theorem drinfeldMorphism_inv_hom_id (X : C) :
    ((ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom) ≫
      drinfeldMorphism X = 𝟙 ((Xᘁ : C)ᘁ : C) := by
  rw [← isoOfLeftDualPairing_exactPairing_swap_inv, drinfeldMorphism_eq_isoOfLeftDualPairing_hom,
    Iso.inv_hom_id]

/-- For an isomorphism `ψ : X ≅ Xᘁᘁ` with `ψ = u_X ∘ θ_X`, the coevaluation of `Xᘁ` followed
by the inverse of `ψ` is the coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of the pairing twisted by `θ`. -/
theorem coevaluation_comp_whiskerLeft_inv_of_hom_eq (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (hψ : ψ.hom = θ.hom.app X ≫ drinfeldMorphism X) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) := by
  have h : ψ = PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X) :=
    Iso.ext (hψ.trans (twist_comp_drinfeldMorphism θ X))
  rw [h]
  exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv (twistedPairing θ X)
    HasRightDual.exact

/-- Morphisms slide through the twisted evaluations as their right mates. -/
theorem whiskerRight_comp_twistedPairing_evaluation (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (twistedPairing θ Y) =
      X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) := by
  have h : Pivotal.rightMate X (Xᘁ : C) Y (Yᘁ : C) f =
      @Pivotal.leftMate C _ _ X (Xᘁ : C) Y (Yᘁ : C) (twistedPairing θ X) (twistedPairing θ Y) f :=
    matesAgree_twistedPairing θ f
  rw [← @Pivotal.leftMate_evaluation C _ _ X (Xᘁ : C) Y (Yᘁ : C) (twistedPairing θ X)
    (twistedPairing θ Y) f, ← h]
  rfl

/-- For a twist, the twisted pairing of a tensor product is the tensor product of the
twisted pairings, under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem twistedPairing_tensor_evaluation {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (twistedPairing θ (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) := by
  have h : Pivotal.rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y)) =
      @Pivotal.leftMate C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
        (twistedPairing θ (X ⊗ Y))
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) (𝟙 (X ⊗ Y)) :=
    matesAgree_twistedPairing_tensor hθ X Y
  have h' := @Pivotal.leftMate_evaluation C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
    ((Yᘁ : C) ⊗ (Xᘁ : C)) (twistedPairing θ (X ⊗ Y))
    (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) (𝟙 (X ⊗ Y))
  rw [id_whiskerRight, Category.id_comp] at h'
  rw [← h', ← h]
  rfl

/-- The composite `u ∘ θ` of a twist and the Drinfeld morphism is natural. -/
theorem twist_comp_drinfeldMorphism_naturality (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    f ≫ θ.hom.app Y ≫ drinfeldMorphism Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ≫ rightAdjointMate (rightAdjointMate f) := by
  rw [twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism]
  exact PivotalCategoryB.isoOfLeftDualPairing_naturality (twistedPairing θ)
    (whiskerRight_comp_twistedPairing_evaluation θ) f

/-- For a twist `θ`, the composite `u ∘ θ` with the Drinfeld morphism is compatible with the
tensor product, through the canonical comparison of double duals. -/
theorem twist_comp_drinfeldMorphism_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    (θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y) := by
  rw [twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism]
  exact PivotalCategoryB.isoOfLeftDualPairing_tensor (twistedPairing θ)
    (twistedPairing_tensor_evaluation hθ) X Y

end TensorCat
