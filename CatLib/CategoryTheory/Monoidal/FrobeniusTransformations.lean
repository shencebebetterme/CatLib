/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:15:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusPairing
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Invertibility from compatibility with duality

Day and Pastro, *Note on Frobenius monoidal functors*, Proposition 7.
For two maps between dual pairs, preservation of the cup and cap forces
the mate of the second map to invert the first. Applied to the transported
pairings this proves pointwise invertibility for transformations preserving
the monoidal and comonoidal structures.
-/

@[expose] public section
open CategoryTheory MonoidalCategory

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The exact pairing statements are adapted from quantum-topology 4934c65.
-/
namespace CategoryTheory.ExactPairing

variable {D : Type*} [Category* D] [MonoidalCategory D]

variable {A B A' B' : D} [ExactPairing A B] [ExactPairing A' B']

/-- For exact pairings `(A, B)` and `(A', B')`, the mate `A' ⟶ A` of a morphism `b : B ⟶ B'`
between the right duals: insert the coevaluation of `(A, B)`, apply `b`, and contract with the
evaluation of `(A', B')`. -/
def mate (b : B ⟶ B') : A' ⟶ A :=
  @leftAdjointMate D _ _ B B' ⟨A⟩ ⟨A'⟩ b

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the evaluations of two exact pairings,
then the mate of `b` is a left inverse of `a`. -/
theorem hom_comp_mate (a : A ⟶ A') (b : B ⟶ B') (h : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) :
    a ≫ mate b = 𝟙 A := by
  let _ : HasLeftDual B := ⟨A⟩
  have ev : B ◁ (mate b : A' ⟶ A) ≫ ε_ A B = b ▷ A' ≫ ε_ A' B' :=
    @leftAdjointMate_comp_evaluation D _ _ B B' ⟨A⟩ ⟨A'⟩ b
  have e : B ◁ (a ≫ (mate b : A' ⟶ A)) ≫ ε_ A B = B ◁ 𝟙 A ≫ ε_ A B := by
    rw [whiskerLeft_comp, Category.assoc, ev, ← Category.assoc, ← tensorHom_def',
      h, whiskerLeft_id, Category.id_comp]
  apply (cancel_mono (ρ_ A).inv).mp
  exact (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := B) (a ≫ mate b)).symm.trans
    ((congrArg (tensorLeftHomEquiv A A B (𝟙_ D)) e).trans
      (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := B) (𝟙 A)))

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the coevaluations of two exact
pairings, then the mate of `b` is a right inverse of `a`. -/
theorem mate_comp_hom (a : A ⟶ A') (b : B ⟶ B') (h : η_ A B ≫ (a ⊗ₘ b) = η_ A' B') :
    mate b ≫ a = 𝟙 A' := by
  have coev : η_ A' B' ≫ (mate b : A' ⟶ A) ▷ B' = η_ A B ≫ A ◁ b :=
    @coevaluation_comp_leftAdjointMate D _ _ B B' ⟨A⟩ ⟨A'⟩ b
  have e : η_ A' B' ≫ ((mate b : A' ⟶ A) ≫ a) ▷ B' = η_ A' B' ≫ (𝟙 A') ▷ B' := by
    rw [comp_whiskerRight, ← Category.assoc, coev, Category.assoc, ← tensorHom_def',
      h, id_whiskerRight, Category.comp_id]
  apply (cancel_epi (λ_ A').hom).mp
  simpa only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using
    congrArg (tensorRightHomEquiv (𝟙_ D) A' B' A').symm e

/-- A morphism of exact pairings is invertible: if `a : A ⟶ A'` and `b : B ⟶ B'` commute with
the coevaluations and with the evaluations of the exact pairings `(A, B)` and `(A', B')`, then
`a` is an isomorphism. -/
theorem isIso_of_hom (a : A ⟶ A') (b : B ⟶ B') (h₁ : η_ A B ≫ (a ⊗ₘ b) = η_ A' B')
    (h₂ : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) : IsIso a :=
  ⟨⟨mate b, hom_comp_mate a b h₂, mate_comp_hom a b h₁⟩⟩

end CategoryTheory.ExactPairing

namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Given `X ⊣ Y` and `X' ⊣ Y'`, a map `f : X ⟶ X'` preserving both
dualities together with `g : Y ⟶ Y'` is inverted by the left mate of `g`. -/
theorem isIso_of_pairing_maps {X Y X' Y' : C}
    [p : ExactPairing X Y] [q : ExactPairing X' Y'] (f : X ⟶ X') (g : Y ⟶ Y')
    (cup : η_ X Y ≫ (f ⊗ₘ g) = η_ X' Y')
    (cap : (g ⊗ₘ f) ≫ ε_ X' Y' = ε_ X Y) : IsIso f :=
  ExactPairing.isIso_of_hom f g cup cap

/-- Comonoidality of `a : F ⟶ G` means it commutes with both the counit
`η` and the splitting `δ` of the oplax structures. -/
class IsComonoidal {F G : C ⥤ D} [F.OplaxMonoidal] [G.OplaxMonoidal] (a : F ⟶ G) : Prop where
  counit : a.app (𝟙_ C) ≫ η G = η F
  tensor (X Y : C) : a.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y)

section Strong

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {a : ∀ X, F.obj X ⟶ G.obj X}

/-- Unit compatibility implies counit compatibility without a naturality assumption. -/
theorem counit_of_unit (h : ε F ≫ a (𝟙_ C) = ε G) : a (𝟙_ C) ≫ η G = η F := by
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, h, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

/-- Tensor compatibility at one pair implies compatibility with the inverse comparison. -/
theorem cotensor_of_tensor {X Y : C}
    (h : μ F X Y ≫ a (X ⊗ Y) = (a X ⊗ₘ a Y) ≫ μ G X Y) :
    a (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a X ⊗ₘ a Y) := by
  apply (cancel_epi (μ F X Y)).mp
  rw [← Category.assoc, h, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal transformation of strong monoidal functors is comonoidal. -/
theorem IsComonoidal.ofMonoidal (τ : F ⟶ G) [h : τ.IsMonoidal] : IsComonoidal τ where
  counit := counit_of_unit (a := τ.app) h.unit
  tensor X Y := cotensor_of_tensor (a := τ.app) (h.tensor X Y)

end Strong

variable {F G : C ⥤ D} [F.LaxMonoidal] [F.OplaxMonoidal] [G.LaxMonoidal] [G.OplaxMonoidal]
  [IsFrobeniusMonoidal F] [IsFrobeniusMonoidal G]
  (a : F ⟶ G)

/-- Local version of Day–Pastro invertibility. For a single dual pair it is enough
to preserve the unit, counit, tensor at `(Y, X)` and cotensor at `(X, Y)`. -/
theorem isIso_app_of_pairing_compatibility (X Y : C) [ExactPairing X Y]
    (unit : ε F ≫ a.app (𝟙_ C) = ε G)
    (counit : a.app (𝟙_ C) ≫ η G = η F)
    (tensor : μ F Y X ≫ a.app (Y ⊗ X) = (a.app Y ⊗ₘ a.app X) ≫ μ G Y X)
    (cotensor : a.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y)) :
    IsIso (a.app X) := by
  let := mapFrobeniusPairing F X Y
  let := mapFrobeniusPairing G X Y
  apply isIso_of_pairing_maps (a.app X) (a.app Y)
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    rw [Category.assoc, Category.assoc, ← cotensor, a.naturality_assoc,
      ← Category.assoc, unit]
  · change _ ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G = μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← Category.assoc, ← tensor, Category.assoc,
      ← a.naturality_assoc, counit]

variable [ha : a.IsMonoidal] [hc : IsComonoidal a]

/-- A monoidal and comonoidal transformation is invertible on any dualizable object. -/
theorem isIso_app_of_pairing (X Y : C) [ExactPairing X Y] : IsIso (a.app X) :=
  isIso_app_of_pairing_compatibility a X Y ha.unit hc.counit (ha.tensor Y X) (hc.tensor X Y)

/-- On a right rigid source a monoidal and comonoidal transformation between
Frobenius monoidal functors is a natural isomorphism. -/
theorem isIso_of_monoidal_comonoidal [RightRigidCategory C] : IsIso a := by
  let (X : C) : IsIso (a.app X) := isIso_app_of_pairing a X (Xᘁ)
  exact NatIso.isIso_of_isIso_app a

end CatLib
