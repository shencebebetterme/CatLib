/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Coherence and endomorphisms of the tensor unit -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Formula (2.8). Cancelling the last left unitor identifies the two ways
of removing one unit from `𝟙 ⊗ (𝟙 ⊗ X)`. -/
theorem leftUnitor_unit_tensor (X : C) : (λ_ (𝟙_ C ⊗ X)).hom = 𝟙_ C ◁ (λ_ X).hom :=
  (cancel_mono (λ_ X).hom).mp (leftUnitor_naturality (λ_ X).hom).symm

/-- The second equality in (2.8) cancels the right unitor of `X`. -/
theorem rightUnitor_tensor_unit (X : C) : (ρ_ (X ⊗ 𝟙_ C)).hom = (ρ_ X).hom ▷ 𝟙_ C :=
  (cancel_mono (ρ_ X).hom).mp (rightUnitor_naturality (ρ_ X).hom).symm

/-- Transporting the tensor product of two endomorphisms of the unit along its
unitor gives their composite, the second identity of Proposition 2.2.10. -/
theorem tensorUnit_tensorHom (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    ← Category.assoc, rightUnitor_naturality, Category.assoc]

/-- Endomorphisms of the tensor unit commute under composition. Whiskering in the
first and second variables commutes, and both unitors identify these actions with composition. -/
theorem tensorUnit_comp_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have right (a : 𝟙_ C ⟶ 𝟙_ C) :
      a ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ a := by
    rw [unitors_equal]
    exact rightUnitor_naturality a
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  have exchange := whisker_exchange_assoc f g (λ_ (𝟙_ C)).hom
  simpa only [right, leftUnitor_naturality, ← Category.assoc, right,
    leftUnitor_naturality] using exchange.symm

end CatLib
