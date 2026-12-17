/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:30 +08:00
-/
import CatLib.TwoCategory.Resolution

/-! Client checks for resolving 1-cells through summands and generators. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib.TwoCategory
namespace TwoResolutionTests
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)] [LocallyAdditive B]
  {P G X : B} {n : ℕ} {D : Fin n → B} (p : DirectSum D P) (b : G ⟶ P)

example : ∃ (i : ∀ j, b ⟶ (b ≫ p.π j) ≫ p.ι₀ j)
    (r : ∀ j, (b ≫ p.π j) ≫ p.ι₀ j ⟶ b), (∑ j, i j ≫ r j) = 𝟙 b :=
  p.resolution b

example : (p.resolutionBicone b).IsBilimit := p.resolutionBilimit b

example {E : Fin 0 → B} (q : DirectSum E P) : IsZero b := by
  rw [IsZero.iff_id_eq_zero]
  simpa using (q.resolution_total b).symm

example (h : Generates G) :
    ∃ (n : ℕ) (a : Fin n → (X ⟶ G)) (b : Fin n → (G ⟶ X))
      (i : ∀ j, 𝟙 X ⟶ a j ≫ b j) (r : ∀ j, a j ≫ b j ⟶ 𝟙 X),
      (∑ j, i j ≫ r j) = 𝟙 (𝟙 X) :=
  h.resolution X

end TwoResolutionTests

#print axioms DirectSum.resolution
#print axioms DirectSum.resolutionBilimit
#print axioms DirectSum.resolution_of_retract
#print axioms Condensation.resolution
#print axioms Generates.resolution
