/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.TwistedPairing.
-/
module
public import CatLib.TensorCategory.Pivotal.Ribbon.Properties
public import CatLib.TensorCategory.TwistedPairing

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # The left duality of a twist and the Drinfeld morphism -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The inverse of the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is
made a right dual of `Xᘁ` by the braiding: the coevaluation of `X` followed by the inverse
braiding, on the right of `Xᘁᘁ`, and the evaluation of `Xᘁ` on the first two factors. -/
theorem drinfeldIso_inv (X : C) :
    (drinfeldIso X).inv =
      (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom := by
  change (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
    ((Xᘁ : C)ᘁ : C) ◁ (𝟙 (Xᘁ : C) ▷ X) ≫ (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom = _
  simp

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
    f ≫ θ.hom.app Y ≫ (drinfeldIso Y).hom =
      (θ.hom.app X ≫ (drinfeldIso X).hom) ≫ rightAdjointMate (rightAdjointMate f) := by
  exact (θ ≪≫ FusionCenter.drinfeldNatIso C).hom.naturality f

/-- For a twist `θ`, the composite `u ∘ θ` with the Drinfeld morphism is compatible with the
tensor product, through the canonical comparison of double duals. -/
theorem twist_comp_drinfeldMorphism_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    (θ.hom.app (X ⊗ Y) ≫ (drinfeldIso (X ⊗ Y)).hom) ≫ (doubleDualTensor X Y).inv =
      (θ.hom.app X ≫ (drinfeldIso X).hom) ⊗ₘ (θ.hom.app Y ≫ (drinfeldIso Y).hom) := by
  exact (BraidingTwist.toPivotal ⟨θ, hθ⟩).tensor_inv X Y

end CatLib.TensorCategory
