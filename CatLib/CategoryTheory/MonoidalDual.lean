/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
/-
Duals and monoidal natural transformations: a monoidal natural transformation between
monoidal functors is invertible at every object that has a dual.
-/
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-! # Monoidal natural transformations and duals -/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace ExactPairing

variable {A B A' B' : D} [ExactPairing A B] [ExactPairing A' B']

/-- For exact pairings `(A, B)` and `(A', B')`, the mate `A' ⟶ A` of a morphism `b : B ⟶ B'`
between the right duals: insert the coevaluation of `(A, B)`, apply `b`, and contract with the
evaluation of `(A', B')`. -/
def mate (b : B ⟶ B') : A' ⟶ A :=
  (λ_ A').inv ≫ η_ A B ▷ A' ≫ (A ◁ b) ▷ A' ≫ (α_ A B' A').hom ≫ A ◁ ε_ A' B' ≫ (ρ_ A).hom

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the evaluations of two exact pairings,
then the mate of `b` is a left inverse of `a`. -/
theorem hom_comp_mate (a : A ⟶ A') (b : B ⟶ B') (h : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) :
    a ≫ mate b = 𝟙 A := by
  have h' : b ▷ A ≫ B' ◁ a ≫ ε_ A' B' = ε_ A B := by
    rw [← h, tensorHom_def, Category.assoc]
  unfold mate
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h',
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the coevaluations of two exact
pairings, then the mate of `b` is a right inverse of `a`. -/
theorem mate_comp_hom (a : A ⟶ A') (b : B ⟶ B') (h : η_ A B ≫ (a ⊗ₘ b) = η_ A' B') :
    mate b ≫ a = 𝟙 A' := by
  have h' : η_ A B ≫ A ◁ b ≫ a ▷ B' = η_ A' B' := by
    rw [← h, tensorHom_def']
  unfold mate
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h',
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- A morphism of exact pairings is invertible: if `a : A ⟶ A'` and `b : B ⟶ B'` commute with
the coevaluations and with the evaluations of the exact pairings `(A, B)` and `(A', B')`, then
`a` is an isomorphism. -/
theorem isIso_of_hom (a : A ⟶ A') (b : B ⟶ B') (h₁ : η_ A B ≫ (a ⊗ₘ b) = η_ A' B')
    (h₂ : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) : IsIso a :=
  ⟨⟨mate b, hom_comp_mate a b h₂, mate_comp_hom a b h₁⟩⟩

end ExactPairing

namespace NatTrans.IsMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- A monoidal natural transformation commutes with the inverse unit comparisons. -/
theorem app_unit_comp_η : τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

/-- A monoidal natural transformation commutes with the inverse tensor comparisons. -/
theorem app_tensor_comp_δ (X Y : C) :
    τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) := by
  rw [← cancel_epi (μ F X Y), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ_assoc, Category.comp_id]

/-- The component at `X` of a monoidal natural transformation between monoidal functors is an
isomorphism as soon as `X` has a right dual `Y`. -/
theorem isIso_app_of_exactPairing (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) := by
  let _ := CatLib.mapExactPairing F X Y
  let _ := CatLib.mapExactPairing G X Y
  refine ExactPairing.isIso_of_hom (τ.app X) (τ.app Y) ?_ ?_
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (τ.app X ⊗ₘ τ.app Y) =
      ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    rw [Category.assoc, Category.assoc, ← app_tensor_comp_δ, τ.naturality_assoc,
      NatTrans.IsMonoidal.unit_assoc]
  · change (τ.app Y ⊗ₘ τ.app X) ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc, app_unit_comp_η]

/-- Every component of a monoidal natural transformation between monoidal functors out of a
right rigid monoidal category is an isomorphism. -/
theorem isIso_app_of_rightRigid [RightRigidCategory C] (X : C) : IsIso (τ.app X) :=
  isIso_app_of_exactPairing τ X Xᘁ

/-- A monoidal natural transformation between monoidal functors out of a right rigid monoidal
category is a natural isomorphism. -/
theorem isIso_of_rightRigid [RightRigidCategory C] : IsIso τ :=
  haveI : ∀ X, IsIso (τ.app X) := isIso_app_of_rightRigid τ
  NatIso.isIso_of_isIso_app τ

end NatTrans.IsMonoidal

end CategoryTheory
