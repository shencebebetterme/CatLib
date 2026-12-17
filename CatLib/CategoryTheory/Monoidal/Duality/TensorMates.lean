/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:54:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding

/-! # Mates for the tensor product of exact pairings -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false

/-- To recognize a mate between two chosen right duals, compare its two evaluations. -/
theorem exactPairing_mate_of_cap {X Y D E : C} [ExactPairing X D] [ExactPairing Y E]
    (f : X ⟶ Y) (g : E ⟶ D) (h : g ▷ X ≫ ε_ X D = E ◁ f ≫ ε_ Y E) :
    @rightAdjointMate C _ _ X Y ⟨D⟩ ⟨E⟩ f = g := by
  let e := tensorRightHomEquiv E X D (𝟙_ C)
  apply (cancel_mono (λ_ D).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y ⟨D⟩ ⟨E⟩ f).symm.trans
    ((congrArg e h.symm).trans (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X E ⟨D⟩ g))

/-- The mate of reassociation reverses the order of the duals (BK 2.1.11). -/
theorem exactPairing_mate_associator {X Y Z D E F : C}
    [ExactPairing X D] [ExactPairing Y E] [ExactPairing Z F] :
    @rightAdjointMate C _ _ ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      ⟨F ⊗ (E ⊗ D)⟩ ⟨(F ⊗ E) ⊗ D⟩ (α_ X Y Z).hom = (α_ F E D).hom := by
  apply exactPairing_mate_of_cap
  simp only [ExactPairing.tensor_evaluation]
  monoidal

variable [BraidedCategory C]

private theorem slide_cap (X D T : C) [ExactPairing X D] :
    (β_ D T).hom ▷ X ≫ (α_ T D X).hom ≫ T ◁ ε_ X D ≫ (ρ_ T).hom =
      (α_ D T X).hom ≫ D ◁ (β_ X T).inv ≫ (α_ D X T).inv ≫ ε_ X D ▷ T ≫ (λ_ T).hom := by
  have h := congrArg (tensorRightHomEquiv (D ⊗ T) X D T).symm (braiding_dual_mate X D T)
  rw [Equiv.symm_apply_apply] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- Dualizing a crossing via the canonical reversed tensor pairings gives the
crossing of the duals in the same sense (BK 2.1.11). -/
theorem exactPairing_mate_braiding {X Y D E : C} [ExactPairing X D] [ExactPairing Y E] :
    @rightAdjointMate C _ _ (X ⊗ Y) (Y ⊗ X) ⟨E ⊗ D⟩ ⟨D ⊗ E⟩ (β_ X Y).hom =
      (β_ D E).hom := by
  apply exactPairing_mate_of_cap
  simp only [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ D E).hom ▷ X ≫ (α_ E D X).hom ≫ E ◁ ε_ X D ≫ (ρ_ E).hom) ▷ Y
        ⊗≫ ε_ Y E := by monoidal
    _ = 𝟙 _ ⊗≫ (D ◁ (β_ X E).inv) ▷ Y ⊗≫
        (ε_ X D ▷ (E ⊗ Y) ≫ (𝟙_ C) ◁ ε_ Y E) ⊗≫ 𝟙 _ := by
      rw [slide_cap]; monoidal
    _ = 𝟙 _ ⊗≫ D ◁ ((β_ X E).inv ▷ Y ≫ (α_ X E Y).hom ≫ X ◁ ε_ Y E ≫ (ρ_ X).hom)
        ⊗≫ ε_ X D := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      have rev : (β_ X E).inv ▷ Y ≫ (α_ X E Y).hom ≫ X ◁ ε_ Y E ≫ (ρ_ X).hom =
          (α_ E X Y).hom ≫ E ◁ (β_ X Y).hom ≫ (α_ E Y X).inv ≫ ε_ Y E ▷ X ≫ (λ_ X).hom :=
        @slide_cap C _ _ (reverseBraiding C) Y E X _
      rw [rev]
      monoidal

/-- The corresponding undercrossing identity uses the reverse braiding. -/
theorem exactPairing_mate_inverse_braiding {X Y D E : C}
    [ExactPairing X D] [ExactPairing Y E] :
    @rightAdjointMate C _ _ (X ⊗ Y) (Y ⊗ X) ⟨E ⊗ D⟩ ⟨D ⊗ E⟩ (β_ Y X).inv =
      (β_ E D).inv :=
  @exactPairing_mate_braiding C _ _ (reverseBraiding C) X Y D E _ _

/-- The evaluation of a tensor pair is the tensor of the two evaluations after
crossing the outer dual past the first cap (BK 2.1.11(v)). -/
theorem exactPairing_tensor_evaluation_braiding {X Y D E : C}
    [ExactPairing X D] [ExactPairing Y E] :
    ε_ (X ⊗ Y) (E ⊗ D) =
      𝟙 _ ⊗≫ (β_ E (D ⊗ X)).hom ▷ Y ⊗≫ (ε_ X D ⊗ₘ ε_ Y E) ⊗≫ 𝟙 _ := by
  have slide : (β_ E (D ⊗ X)).hom ≫ ε_ X D ▷ E ≫ (λ_ E).hom =
      E ◁ ε_ X D ≫ (ρ_ E).hom := by
    rw [← braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  calc
    _ = 𝟙 _ ⊗≫ (E ◁ ε_ X D ≫ (ρ_ E).hom) ▷ Y ⊗≫ ε_ Y E := by
      rw [ExactPairing.tensor_evaluation]; monoidal
    _ = _ := by rw [← slide, tensorHom_def]; monoidal

/-- The coevaluation of a tensor pair is obtained by crossing the inner dual
past the second cup (BK 2.1.11(vi)). -/
theorem exactPairing_tensor_coevaluation_braiding {X Y D E : C}
    [ExactPairing X D] [ExactPairing Y E] :
    η_ (X ⊗ Y) (E ⊗ D) =
      𝟙 _ ⊗≫ (η_ X D ⊗ₘ η_ Y E) ⊗≫ X ◁ (β_ D (Y ⊗ E)).hom ⊗≫ 𝟙 _ := by
  have slide : (ρ_ D).inv ≫ D ◁ η_ Y E ≫ (β_ D (Y ⊗ E)).hom =
      (λ_ D).inv ≫ η_ Y E ▷ D := by
    rw [braiding_naturality_right, braiding_tensorUnit_right]
    simp
  calc
    _ = η_ X D ⊗≫ X ◁ ((λ_ D).inv ≫ η_ Y E ▷ D) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_coevaluation]; monoidal
    _ = _ := by rw [← slide, tensorHom_def]; monoidal

/-- The evaluation formula with the undercrossing. -/
theorem exactPairing_tensor_evaluation_inverse_braiding {X Y D E : C}
    [ExactPairing X D] [ExactPairing Y E] :
    ε_ (X ⊗ Y) (E ⊗ D) =
      𝟙 _ ⊗≫ (β_ (D ⊗ X) E).inv ▷ Y ⊗≫ (ε_ X D ⊗ₘ ε_ Y E) ⊗≫ 𝟙 _ :=
  @exactPairing_tensor_evaluation_braiding C _ _ (reverseBraiding C) X Y D E _ _

/-- The coevaluation formula with the undercrossing. -/
theorem exactPairing_tensor_coevaluation_inverse_braiding {X Y D E : C}
    [ExactPairing X D] [ExactPairing Y E] :
    η_ (X ⊗ Y) (E ⊗ D) =
      𝟙 _ ⊗≫ (η_ X D ⊗ₘ η_ Y E) ⊗≫ X ◁ (β_ (Y ⊗ E) D).inv ⊗≫ 𝟙 _ :=
  @exactPairing_tensor_coevaluation_braiding C _ _ (reverseBraiding C) X Y D E _ _

end CatLib
