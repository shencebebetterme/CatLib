/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the central Hopf monad is quasitriangular.
-/
public import CatLib.TensorCategory.Center.Monad.Existence
public import CatLib.TensorCategory.Center.Monad.ModulesBraiding

@[expose] public section
/-! # The central Hopf monad is quasitriangular -/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}

/-- The canonical family of the central Hopf monad is an R-matrix. -/
theorem Structure.isRMatrix (s : Z.Structure) [s.toMonad.IsHopfMonad] :
    s.toMonad.IsRMatrix s.rMatrix where
  natural {X X' Y Y'} f g := by
    change _ ≫ s.rMatrix X' Y' = s.rMatrix X Y ≫ (Z.map g ⊗ₘ Z.map f)
    rw [s.rMatrix_eq, s.rMatrix_eq, map_eq, map_eq]
    exact rMatrix_naturality Z.conjCoend f g
  comm_δ X Y := by
    change Z.map (s.rMatrix X Y) ≫ s.δ _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X) =
      s.δ X Y ≫ s.rMatrix _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X)
    rw [s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.δ_eq, s.μ_app, s.μ_app, map_eq]
    exact rMatrix_comul Z.conjCoend X Y
  tensor_left X Y W := by
    change s.rMatrix _ W ≫ (Z.cowedge W).pt ◁ s.δ X Y = _ ≫ X ◁ s.rMatrix Y W ≫ _ ≫
      s.rMatrix X (Z.cowedge W).pt ▷ _ ≫ (s.μ.app W ▷ _) ▷ _ ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    have h := rMatrix_tensor_left Z.conjCoend X Y W
    rw [tensorHom_id] at h
    exact h
  tensor_right X Y W := by
    change s.rMatrix X _ ≫ s.δ Y W ▷ (Z.cowedge X).pt = _ ≫ s.rMatrix X Y ▷ W ≫ _ ≫
      (Z.cowedge Y).pt ◁ s.rMatrix (Z.cowedge X).pt W ≫
        (Z.cowedge Y).pt ◁ (Z.cowedge W).pt ◁ s.μ.app X ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    exact rMatrix_tensor_right Z.conjCoend X Y W
  unit_left X := by
    change s.rMatrix _ X ≫ (Z.cowedge X).pt ◁ s.ε ≫ _ = _ ≫ s.η.app X
    rw [s.rMatrix_eq, s.ε_eq, s.η_app]
    change ((Z.conjCoend (𝟙_ C)).u X ≫ (Z.conjCoend X).ι ▷ (Z.conjCoend (𝟙_ C)).T) ≫
      (Z.conjCoend X).T ◁ comulUnit Z.conjCoend ≫ (ρ_ (Z.conjCoend X).T).hom =
        (λ_ X).hom ≫ (Z.conjCoend X).ι
    rw [Category.assoc, ← whisker_exchange_assoc, ← Category.assoc, u_comulUnit]
    simp
  unit_right X := by
    change s.rMatrix X _ ≫ s.ε ▷ (Z.cowedge X).pt ≫ _ = _ ≫ s.η.app X
    rw [s.rMatrix_eq, s.ε_eq, s.η_app]
    change ((Z.conjCoend X).u (𝟙_ C) ≫ (Z.conjCoend (𝟙_ C)).ι ▷ (Z.conjCoend X).T) ≫
      comulUnit Z.conjCoend ▷ (Z.conjCoend X).T ≫ (λ_ (Z.conjCoend X).T).hom =
        (ρ_ X).hom ≫ (Z.conjCoend X).ι
    rw [Category.assoc, ← comp_whiskerRight_assoc, ι_comulUnit, id_whiskerRight, Category.id_comp]
    simp [ConjCoend.ι]

end CategoryTheory.Centralizer
