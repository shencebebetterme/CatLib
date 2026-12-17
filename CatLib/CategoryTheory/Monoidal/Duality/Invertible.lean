/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleObjects
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # The duality criterion for tensor-invertibility (§2.11) -/

@[expose] public section
namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Left tensoring by a two-sided inverse of `X` is quasi-inverse to left tensoring by `X`. -/
def tensorLeftEquivalenceOfInverse {X Y : C} (eXY : X ⊗ Y ≅ 𝟙_ C)
    (eYX : Y ⊗ X ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso eYX.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (curriedTensor C).mapIso eXY ≪≫ leftUnitorNatIso C)

/-- Right tensoring by a two-sided inverse of `X` is quasi-inverse to right tensoring by `X`. -/
def tensorRightEquivalenceOfInverse {X Y : C} (eXY : X ⊗ Y ≅ 𝟙_ C)
    (eYX : Y ⊗ X ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight X) (tensorRight Y)
    ((rightUnitorNatIso C).symm ≪≫ (curriedTensor C).flip.mapIso eXY.symm ≪≫ tensorRightTensor X Y)
    ((tensorRightTensor Y X).symm ≪≫ (curriedTensor C).flip.mapIso eYX ≪≫ rightUnitorNatIso C)

/-- Tensoring on the left by an invertible object is an equivalence. -/
theorem IsTensorInvertible.isEquivalence_tensorLeft {X : C} (hX : IsTensorInvertible X) :
    (tensorLeft X).IsEquivalence := by
  obtain ⟨Y, ⟨eXY⟩, ⟨eYX⟩⟩ := hX
  exact (tensorLeftEquivalenceOfInverse eXY eYX).isEquivalence_functor

/-- Tensoring on the right by an invertible object is an equivalence. -/
theorem IsTensorInvertible.isEquivalence_tensorRight {X : C} (hX : IsTensorInvertible X) :
    (tensorRight X).IsEquivalence := by
  obtain ⟨Y, ⟨eXY⟩, ⟨eYX⟩⟩ := hX
  exact (tensorRightEquivalenceOfInverse eXY eYX).isEquivalence_functor

private theorem pairing_isIso_of_tensor_equivalences (X Y : C) [ExactPairing X Y]
    [(tensorLeft X).IsEquivalence] [(tensorRight X).IsEquivalence] :
    IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  constructor
  · have h : IsIso ((tensorLeftAdjunction X Y).counit.app (𝟙_ C)) := inferInstance
    change IsIso (Y ◁ 𝟙 _ ≫ (α_ Y X (𝟙_ C)).inv ≫ ε_ X Y ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) at h
    simpa only [whiskerLeft_id, Category.id_comp, unitors_equal, rightUnitor_naturality,
      isIso_comp_left_iff] using h
  · have h : IsIso ((tensorRightAdjunction X Y).unit.app (𝟙_ C)) := inferInstance
    change IsIso ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ X Y ≫ (α_ (𝟙_ C) X Y).inv ≫ 𝟙 _ ▷ Y) at h
    simpa only [id_whiskerRight, Category.comp_id, ← unitors_inv_equal,
      ← leftUnitor_inv_naturality_assoc, isIso_comp_right_iff] using h

/-- For an invertible object, evaluation and coevaluation for every exact pairing are
isomorphisms. They are the counit and unit of tensor adjunctions, evaluated at the unit object. -/
theorem IsTensorInvertible.pairing_isIso {X : C} (hX : IsTensorInvertible X)
    (Y : C) [ExactPairing X Y] : IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  have := hX.isEquivalence_tensorLeft
  have := hX.isEquivalence_tensorRight
  exact pairing_isIso_of_tensor_equivalences X Y

/-- Evaluation and coevaluation are isomorphisms also when the second partner is invertible. -/
theorem IsTensorInvertible.pairing_isIso_of_second {X : C} (hX : IsTensorInvertible X)
    (Y : C) [ExactPairing Y X] : IsIso (ε_ Y X) ∧ IsIso (η_ Y X) := by
  have := hX.isEquivalence_tensorLeft
  have := hX.isEquivalence_tensorRight
  have := (tensorLeftAdjunction Y X).isEquivalence_right_of_isEquivalence_left
  have := (tensorRightAdjunction Y X).isEquivalence_left_of_isEquivalence_right
  exact pairing_isIso_of_tensor_equivalences Y X

/-- Definition 2.11.1 agrees with admitting a two-sided inverse whenever a dual is given. -/
theorem isTensorInvertible_iff_pairing_isIso (X Y : C) [ExactPairing X Y] :
    IsTensorInvertible X ↔ IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  refine ⟨fun h ↦ h.pairing_isIso Y, ?_⟩
  rintro ⟨_, _⟩
  exact isTensorInvertible_of_pairing X Y

/-- The partner of an invertible object in an exact pairing is also invertible (2.11.3(i)). -/
theorem IsTensorInvertible.dual {X : C} (hX : IsTensorInvertible X) (Y : C)
    [ExactPairing X Y] : IsTensorInvertible Y := by
  obtain ⟨_, _⟩ := hX.pairing_isIso Y
  exact ⟨X, ⟨asIso (ε_ X Y)⟩, ⟨(asIso (η_ X Y)).symm⟩⟩

/-- Left and right duals of an invertible object are isomorphic (2.11.3(i)). -/
noncomputable def IsTensorInvertible.dualIso {X : C} (hX : IsTensorInvertible X)
    (L R : C) [ExactPairing L X] [ExactPairing X R] : L ≅ R := by
  obtain ⟨_, _⟩ := hX.pairing_isIso R
  obtain ⟨_, _⟩ := hX.pairing_isIso_of_second L
  exact (ρ_ L).symm ≪≫ whiskerLeftIso L (asIso (η_ X R)) ≪≫ (α_ L X R).symm ≪≫
    whiskerRightIso (asIso (η_ L X)).symm R ≪≫ λ_ R

end CatLib
