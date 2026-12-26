/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.Mate.
-/
module
/-
Calculus of mates with respect to arbitrary exact pairings.
-/
public import CatLib.TensorCategory.Center.Averaging.Mate

@[expose] public section
/-! # Calculus of mates -/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Tensor

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

variable (X X')

/-- The mate of a right unitor is an inverse left unitor. -/
theorem rightMate_rightUnitor_hom :
    rightMate (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') X X' (ρ_ X).hom = (λ_ X').inv := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

end Tensor

section LeftBasic

variable (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y]

/-- A morphism `g : Y' ⟶ X'` which slides through the coevaluations `𝟙 ⟶ X' ⊗ X`,
`𝟙 ⟶ Y' ⊗ Y` like the left mate of `f` is the left mate of `f`. -/
theorem eq_leftMate_of_coevaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : η_ Y' Y ≫ g ▷ Y = η_ X' X ≫ X' ◁ f) : g = leftMate X X' Y Y' f := by
  have h' := coevaluation_leftMate X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (λ_ Y').inv ≫ (η_ Y' Y ≫ u ▷ Y) ▷ Y' ≫ (α_ X' Y Y').hom ≫
      X' ◁ ε_ Y' Y ≫ (ρ_ X').hom := by
    intro u
    calc u = 𝟙 _ ⊗≫ (η_ Y' Y ▷ Y' ⊗≫ Y' ◁ ε_ Y' Y) ⊗≫ u := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ Y' ⊗≫ (Y' ◁ ε_ Y' Y ≫ u ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ Y' ⊗≫ (u ▷ (Y ⊗ Y') ≫ X' ◁ ε_ Y' Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  rw [key g, key (leftMate X X' Y Y' f), h, h']

/-- A morphism `g : Y' ⟶ X'` which slides through the evaluations `X ⊗ X' ⟶ 𝟙`,
`Y ⊗ Y' ⟶ 𝟙` like the left mate of `f` is the left mate of `f`. -/
theorem eq_leftMate_of_evaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : X ◁ g ≫ ε_ X' X = f ▷ Y' ≫ ε_ Y' Y) : g = leftMate X X' Y Y' f := by
  have h' := leftMate_evaluation X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (λ_ Y').inv ≫ η_ X' X ▷ Y' ≫ (α_ X' X Y').hom ≫
      X' ◁ (X ◁ u ≫ ε_ X' X) ≫ (ρ_ X').hom := by
    intro u
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ X' X ▷ Y' ≫ (X' ⊗ X) ◁ u) ⊗≫ X' ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ u ⊗≫ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = u := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key (leftMate X X' Y Y' f), h, h']

/-- The left mate of an identity, for one and the same pairing, is the identity. -/
theorem leftMate_id : leftMate X X' X X' (𝟙 X) = 𝟙 X' :=
  (eq_leftMate_of_coevaluation X X' X X' (𝟙 X) (𝟙 X') (by simp)).symm

variable {X X' Y Y'}

/-- The left mate of a composite is the composite of the left mates in the opposite order. -/
theorem leftMate_comp {Z Z' : C} [ExactPairing Z' Z] (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftMate X X' Z Z' (f ≫ g) = leftMate Y Y' Z Z' g ≫ leftMate X X' Y Y' f := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [comp_whiskerRight, ← Category.assoc, coevaluation_leftMate,
    Category.assoc, whisker_exchange, ← Category.assoc, coevaluation_leftMate]
  simp

/-- For the tensor pairings, the left mate of `f ▷ U` is `U' ◁` the left mate of `f`. -/
theorem leftMate_whiskerRight (f : X ⟶ Y) (U U' : C) [ExactPairing U' U] :
    leftMate (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) = U' ◁ leftMate X X' Y Y' f := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ U' U ⊗≫ U' ◁ (η_ Y' Y ≫ leftMate X X' Y Y' f ▷ Y) ▷ U ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [coevaluation_leftMate]; monoidal

/-- For the tensor pairings, the left mate of `Z ◁ g` is the left mate of `g` whiskered by
`Z'`. -/
theorem leftMate_whiskerLeft (Z Z' : C) [ExactPairing Z' Z] (g : X ⟶ Y) :
    leftMate (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) = leftMate X X' Y Y' g ▷ Z' := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ Y' Y ⊗≫ (Y' ◁ η_ Z' Z ≫ leftMate X X' Y Y' g ▷ (Z' ⊗ Z)) ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = (η_ Y' Y ≫ leftMate X X' Y Y' g ▷ Y) ⊗≫ (X' ◁ η_ Z' Z) ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = η_ X' X ⊗≫ X' ◁ (𝟙_ C ◁ g ≫ η_ Z' Z ▷ Y) ⊗≫ 𝟙 _ := by
      rw [coevaluation_leftMate]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end LeftBasic

section Agree

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

variable (X X') in
/-- For one and the same two-sided dual, the two mates of an identity agree. -/
theorem matesAgree_id : MatesAgree X X' X X' (𝟙 X) := by
  dsimp only [MatesAgree]
  rw [rightMate_id, leftMate_id]

/-- If the two mates of `f` agree and the two mates of `g` agree, so do those of `f ≫ g`. -/
theorem matesAgree_comp {Z Z' : C} [ExactPairing Z Z'] [ExactPairing Z' Z] {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : MatesAgree X X' Y Y' f) (hg : MatesAgree Y Y' Z Z' g) :
    MatesAgree X X' Z Z' (f ≫ g) := by
  dsimp only [MatesAgree] at hf hg ⊢
  rw [rightMate_comp (Y' := Y'), leftMate_comp (Y' := Y'), hf, hg]

/-- If the two mates of `f` agree, so do those of `f ▷ U`, for the tensor pairings. -/
theorem matesAgree_whiskerRight {f : X ⟶ Y} (hf : MatesAgree X X' Y Y' f) (U U' : C)
    [ExactPairing U U'] [ExactPairing U' U] :
    MatesAgree (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) := by
  dsimp only [MatesAgree] at hf ⊢
  rw [rightMate_whiskerRight, leftMate_whiskerRight, hf]

/-- If the two mates of `g` agree, so do those of `Z ◁ g`, for the tensor pairings. -/
theorem matesAgree_whiskerLeft (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z] {g : X ⟶ Y}
    (hg : MatesAgree X X' Y Y' g) :
    MatesAgree (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) := by
  dsimp only [MatesAgree] at hg ⊢
  rw [rightMate_whiskerLeft, leftMate_whiskerLeft, hg]

/-- If the two mates of `f` and of `g` agree, so do those of `f ⊗ₘ g`, for the tensor
pairings. -/
theorem matesAgree_tensorHom {U U' W W' : C} [ExactPairing U U'] [ExactPairing U' U]
    [ExactPairing W W'] [ExactPairing W' W] {f : X ⟶ Y} {g : U ⟶ W}
    (hf : MatesAgree X X' Y Y' f) (hg : MatesAgree U U' W W' g) :
    MatesAgree (X ⊗ U) (U' ⊗ X') (Y ⊗ W) (W' ⊗ Y') (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact matesAgree_comp (matesAgree_whiskerRight hf U U') (matesAgree_whiskerLeft Y Y' hg)

/-- Agreement of the mates of an identity, between two two-sided duals of one object, is
symmetric in the two duals. -/
theorem matesAgree_id_symm {X'' : C} [ExactPairing X X''] [ExactPairing X'' X]
    (h : MatesAgree X X' X X'' (𝟙 X)) : MatesAgree X X'' X X' (𝟙 X) := by
  dsimp only [MatesAgree] at h ⊢
  have hr : rightMate X X'' X X' (𝟙 X) ≫ rightMate X X' X X'' (𝟙 X) = 𝟙 X' := by
    rw [← rightMate_comp, Category.comp_id, rightMate_id]
  have hl : leftMate X X' X X'' (𝟙 X) ≫ leftMate X X'' X X' (𝟙 X) = 𝟙 X'' := by
    rw [← leftMate_comp, Category.comp_id, leftMate_id]
  calc rightMate X X'' X X' (𝟙 X)
      = rightMate X X'' X X' (𝟙 X) ≫ leftMate X X' X X'' (𝟙 X) ≫ leftMate X X'' X X' (𝟙 X) := by
        rw [hl, Category.comp_id]
    _ = leftMate X X'' X X' (𝟙 X) := by
        rw [← h, ← Category.assoc, hr, Category.id_comp]

end Agree

section Flip

variable (A A' A'' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing A' A'']
  [ExactPairing A'' A']

/-- Let `A'` be a two-sided dual of `A`, and `A''` a two-sided dual of `A'`. If the two mates of
the evaluation `A' ⊗ A ⟶ 𝟙` agree, for the tensor pairings of `A' ⊗ A` with `A' ⊗ A''`, then
`A` and `A''` are compatible two-sided duals of `A'`: the two mates of the identity of `A'`
agree. -/
theorem matesAgree_id_of_matesAgree_evaluation
    (h : MatesAgree (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A')) :
    MatesAgree A' A'' A' A (𝟙 A') := by
  have hu : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hr : η_ A' A'' = rightMate (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A') := by
    apply eq_rightMate_of_coevaluation
    rw [ExactPairing.tensor_coevaluation, hu]
    symm
    calc
      _ = η_ A' A'' ⊗≫ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ▷ A'' ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have hl : η_ A' A ≫ A' ◁ leftMate A' A'' A' A (𝟙 A') =
      leftMate (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A') := by
    apply eq_leftMate_of_coevaluation
    rw [ExactPairing.tensor_coevaluation, hu]
    dsimp only [leftMate]
    monoidal
  dsimp only [MatesAgree] at h ⊢
  symm
  apply eq_rightMate_of_coevaluation
  rw [hl, ← h, ← hr, id_whiskerRight, Category.comp_id]

end Flip

end CenterInduction
