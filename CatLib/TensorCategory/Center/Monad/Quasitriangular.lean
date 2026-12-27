/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the central Hopf monad is quasitriangular.
-/
public import CatLib.TensorCategory.Center.Monad.Existence
public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Free
public import CatLib.TensorCategory.Center.Monad.ModulesBraiding

@[expose] public section
/-! # The central Hopf monad is quasitriangular -/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}

open CatLib.Bimonad

/-- The canonical invertible R-matrix in the classification of braidings. -/
noncomputable def Structure.matrix (s : Z.Structure) : RMatrix s.toMonad where
  R := s.exchange
  invertible := s.exchange_invertible
  linear X Y := by
    symm
    change Z.map (s.rMatrix X Y) ≫ s.δ _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X) =
      s.δ X Y ≫ s.rMatrix _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X)
    rw [s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.δ_eq, s.μ_app, s.μ_app, map_eq]
    exact rMatrix_comul Z.conjCoend X Y
  reverse := by
    apply Exchange.reverse_of_tensor_left
    intro X Y W
    change s.rMatrix _ W ≫ (Z.cowedge W).pt ◁ s.δ X Y = _ ≫ X ◁ s.rMatrix Y W ≫ _ ≫
      s.rMatrix X (Z.cowedge W).pt ▷ _ ≫ (s.μ.app W ▷ _) ▷ _ ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    have h := rMatrix_tensor_left Z.conjCoend X Y W
    rw [tensorHom_id] at h
    exact h
  forward := by
    apply Exchange.forward_of_tensor_right
    intro X Y W
    change s.rMatrix X _ ≫ s.δ Y W ▷ (Z.cowedge X).pt = _ ≫ s.rMatrix X Y ▷ W ≫ _ ≫
      (Z.cowedge Y).pt ◁ s.rMatrix (Z.cowedge X).pt W ≫
        (Z.cowedge Y).pt ◁ (Z.cowedge W).pt ◁ s.μ.app X ≫ _
    rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
    exact rMatrix_tensor_right Z.conjCoend X Y W

/-- The exchange is normalized at both unit objects. -/
theorem Structure.normalized (s : Z.Structure) : s.exchange.Normalized :=
  s.matrix.normalized

end CategoryTheory.Centralizer
