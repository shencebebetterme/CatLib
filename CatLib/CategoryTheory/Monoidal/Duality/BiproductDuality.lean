/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Duals of invertible objects and finite direct sums

These constructions give duals to graded vector spaces by taking the inverse
degree on each homogeneous line and extending over a finite homogeneous basis.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Two-sided tensor inverses `X` and `Y` form an exact pairing. The two given
isomorphisms need not already satisfy the triangle identities: adjointification
in the one-object bicategory adjusts the evaluation to satisfy them. -/
@[instance_reducible] def exactPairingOfTensorInverse {X Y : C}
    (unit : 𝟙_ C ≅ X ⊗ Y) (counit : Y ⊗ X ≅ 𝟙_ C) :
    ExactPairing X Y := by
  let s := MonoidalSingleObj.star C
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (a := s) (b := s)
    (f := X) (g := Y) unit counit
  let adj : Bicategory.Adjunction (a := s) (b := s) X Y := e.adj
  refine ⟨adj.unit, adj.counit, ?_, ?_⟩
  · have h := adj.right_triangle
    simp [Bicategory.rightZigzag, bicategoricalComp] at h
    exact h
  · have h := adj.left_triangle
    simp [Bicategory.leftZigzag, bicategoricalComp] at h
    exact h

-- Slide the inclusions and projections through the associator in the two triangle diagrams.

private theorem leftTriangleTerm {A B D E P Q : C}
    (c : 𝟙_ C ⟶ A ⊗ B) (e : D ⊗ E ⟶ 𝟙_ C)
    (a : A ⟶ P) (b : B ⟶ Q) (d : Q ⟶ D) (f : P ⟶ E) :
    (c ≫ (a ⊗ₘ b)) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ((d ⊗ₘ f) ≫ e) =
      (𝟙_ C ◁ f) ≫ c ▷ E ≫ (α_ A B E).hom ≫ A ◁ ((b ≫ d) ▷ E) ≫
        A ◁ e ≫ a ▷ (𝟙_ C) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  simp only [← id_tensorHom, ← tensorHom_id, associator_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have move : c ⊗ₘ f = (c ⊗ₘ 𝟙 P) ≫ ((𝟙 A ⊗ₘ 𝟙 B) ⊗ₘ f) := by
    simp only [id_tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [move, Category.assoc, associator_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ← Category.assoc]

private theorem rightTriangleTerm {A B D E P Q : C}
    (c : 𝟙_ C ⟶ A ⊗ B) (e : D ⊗ E ⟶ 𝟙_ C)
    (a : A ⟶ P) (b : B ⟶ Q) (d : Q ⟶ D) (f : P ⟶ E) :
    Q ◁ (c ≫ (a ⊗ₘ b)) ≫ (α_ Q P Q).inv ≫ ((d ⊗ₘ f) ≫ e) ▷ Q =
      d ▷ (𝟙_ C) ≫ D ◁ c ≫ (α_ D A B).inv ≫ (D ◁ (a ≫ f)) ▷ B ≫
        e ▷ B ≫ (𝟙_ C ◁ b) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  simp only [← id_tensorHom, ← tensorHom_id, associator_inv_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have move : d ⊗ₘ c = (𝟙 Q ⊗ₘ c) ≫ (d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 B)) := by
    simp only [id_tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [move, Category.assoc, associator_inv_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ← Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
variable {J : Type} [Fintype J] (X Y : J → C) [∀ j, ExactPairing (X j) (Y j)]

/-- Coevaluation on a finite sum uses the inclusions of each paired summand. -/
def sumCoevaluation : 𝟙_ C ⟶ (⨁ X) ⊗ (⨁ Y) :=
  ∑ j, η_ (X j) (Y j) ≫ (biproduct.ι X j ⊗ₘ biproduct.ι Y j)

/-- Evaluation on a finite sum pairs the two matching projections. -/
def sumEvaluation : (⨁ Y) ⊗ (⨁ X) ⟶ 𝟙_ C :=
  ∑ j, (biproduct.π Y j ⊗ₘ biproduct.π X j) ≫ ε_ (X j) (Y j)

/-- Pair finite sums of dual objects by matching equal summands. The inclusions
and projections kill the mixed terms in each triangle identity. -/
@[instance_reducible] def exactPairingBiproduct : ExactPairing (⨁ X) (⨁ Y) where
  coevaluation' := sumCoevaluation X Y
  evaluation' := sumEvaluation X Y
  coevaluation_evaluation' := by
    classical
    simp only [sumCoevaluation, sumEvaluation, whiskerLeft_sum, sum_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum, rightTriangleTerm]
    trans ∑ j, (ρ_ _).hom ≫ (biproduct.π Y j ≫ biproduct.ι Y j) ≫ (λ_ _).inv
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp [ExactPairing.coevaluation_evaluation_assoc]
      · intro i _ hij
        simp [biproduct.ι_π_ne _ hij]
      · simp
    · rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  evaluation_coevaluation' := by
    classical
    simp only [sumCoevaluation, sumEvaluation, sum_whiskerRight, whiskerLeft_sum,
      Preadditive.sum_comp, Preadditive.comp_sum, leftTriangleTerm]
    trans ∑ j, (λ_ _).hom ≫ (biproduct.π X j ≫ biproduct.ι X j) ≫ (ρ_ _).inv
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single j]
      · simp [ExactPairing.evaluation_coevaluation_assoc]
      · intro i _ hij
        simp [biproduct.ι_π_ne _ hij]
      · simp
    · rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]

/-- If each summand of a finite biproduct has a right dual, the sum of those
duals is a right dual of every object `P` isomorphic to the biproduct. -/
@[instance_reducible] def hasRightDualOfBiproduct {P : C} (V : J → C) [∀ j, HasRightDual (V j)]
    (e : P ≅ ⨁ V) : HasRightDual P := by
  let D := fun j ↦ (V j)ᘁ
  letI := exactPairingBiproduct V D
  exact { rightDual := ⨁ D, exact := exactPairingCongrLeft e }

/-- Left duals also extend over a finite biproduct decomposition of `P`. -/
@[instance_reducible] def hasLeftDualOfBiproduct {P : C} (V : J → C) [∀ j, HasLeftDual (V j)]
    (e : P ≅ ⨁ V) : HasLeftDual P := by
  let D := fun j ↦ ᘁ(V j)
  letI := exactPairingBiproduct D V
  exact { leftDual := ⨁ D, exact := exactPairingCongrRight e }

section Semisimple
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a finite direct sum of invertible simples, the inverses of the summands
supply both duals. This applies to every grading group, including infinite ones. -/
@[instance_reducible] def rigidOfSemisimpleInvertibles
    (semisimple : ∀ P : D, IsFiniteSemisimple P)
    (invertible : ∀ S : D, Simple S → IsTensorInvertible S) : RigidCategory D where
  rightDual P := Classical.choice <| by
    obtain ⟨n, V, hV, ⟨e⟩⟩ := semisimple P
    have duals (j : Fin n) : Nonempty (HasRightDual (V j)) := by
      obtain ⟨W, ⟨i⟩, ⟨i'⟩⟩ := invertible _ (hV j)
      exact ⟨{ rightDual := W, exact := exactPairingOfTensorInverse i.symm i' }⟩
    let (j : Fin n) : HasRightDual (V j) := (duals j).some
    exact ⟨hasRightDualOfBiproduct V e⟩
  leftDual P := Classical.choice <| by
    obtain ⟨n, V, hV, ⟨e⟩⟩ := semisimple P
    have duals (j : Fin n) : Nonempty (HasLeftDual (V j)) := by
      obtain ⟨W, ⟨i⟩, ⟨i'⟩⟩ := invertible _ (hV j)
      exact ⟨{ leftDual := W, exact := exactPairingOfTensorInverse i'.symm i }⟩
    let (j : Fin n) : HasLeftDual (V j) := (duals j).some
    exact ⟨hasLeftDualOfBiproduct V e⟩

end Semisimple

end CatLib
