/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:01:04 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SignedForm
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality

/-! # Dimensions and forms on finite direct sums

No assumption on endomorphisms of the tensor unit is needed. We
evaluate a closed crossing using the direct sum pairing. Only
matching inclusions and projections contribute to the sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear k C]

/-- The tensor unit has a symmetric nondegenerate form of dimension one. -/
def SignedForm.unit (k : Type*) [CommRing k] (C : Type*) [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear k C] :
    SignedForm (1 : k) 1 C where
  X := 𝟙_ C
  Y := 𝟙_ C
  self := Iso.refl _
  dimension := by
    change (ρ_ (𝟙_ C)).inv ≫ (β_ _ _).hom ≫ (ρ_ _).hom = _
    rw [one_smul, braiding_tensorUnit_left]
    monoidal_coherence
  symmetry := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp, one_smul]

variable [MonoidalPreadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J]

theorem crossingClosure_biproduct (X Y : J → C) [∀ j, ExactPairing (X j) (Y j)] :
    letI := exactPairingBiproduct X Y
    crossingClosure (⨁ X) (⨁ Y) = ∑ j, crossingClosure (X j) (Y j) := by
  classical
  change sumCoevaluation X Y ≫ (β_ _ _).hom ≫ sumEvaluation X Y = _
  simp only [sumCoevaluation, sumEvaluation, Preadditive.sum_comp, Category.assoc,
    braiding_naturality_assoc, Preadditive.comp_sum, tensorHom_comp_tensorHom_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [crossingClosure]
  · intro j _ hij
    simp [biproduct.ι_π_ne _ hij]
  · simp

/-- Categorical dimension adds on finite sums. -/
theorem HasDimension.biproduct {t : J → k} {X : J → C}
    (h : ∀ j, HasDimension (t j) (X j)) :
    HasDimension (∑ j, t j) (⨁ X) := by
  choose Y hp hd using h
  let := hp
  refine ⟨⨁ Y, exactPairingBiproduct X Y, ?_⟩
  rw [crossingClosure_biproduct, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun j _ => hd j)

namespace SignedForm
variable {s : k} {t : J → k}

/-- The orthogonal sum of forms, of either sign. -/
def directSum (P : ∀ j, SignedForm (t j) s C) : SignedForm (∑ j, t j) s C where
  X := ⨁ fun j => (P j).X
  Y := ⨁ fun j => (P j).Y
  pair := exactPairingBiproduct _ _
  self := biproduct.mapIso fun j => (P j).self
  dimension := by
    rw [crossingClosure_biproduct, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun j _ => (P j).dimension)
  symmetry := by
    let X := fun j => (P j).X
    let Y := fun j => (P j).Y
    let e := biproduct.mapIso fun j => (P j).self
    have h : (e.hom ⊗ₘ 𝟙 (⨁ X)) ≫ sumEvaluation X Y =
        ∑ j, (biproduct.π X j ⊗ₘ biproduct.π X j) ≫ (P j).bilinear := by
      simp only [e, X, Y, sumEvaluation, Preadditive.comp_sum,
        tensorHom_comp_tensorHom_assoc, bilinear, biproduct.mapIso_hom,
        biproduct.map_π, Category.id_comp, Category.comp_id]
    change (β_ _ _).hom ≫ (e.hom ⊗ₘ 𝟙 (⨁ X)) ≫ sumEvaluation X Y =
      s • ((e.hom ⊗ₘ 𝟙 (⨁ X)) ≫ sumEvaluation X Y)
    rw [h, Preadditive.comp_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← braiding_naturality_assoc, ← Linear.comp_smul]
    exact congrArg (fun f => (biproduct.π X j ⊗ₘ biproduct.π X j) ≫ f) (P j).symmetry

/-- Change the displayed dimension using an equality of scalars. -/
def reparam {a b : k} (P : SignedForm a s C) (e : a = b) : SignedForm b s C where
  X := P.X
  Y := P.Y
  self := P.self
  dimension := P.dimension.trans (congrArg (· • 𝟙 (𝟙_ C)) e)
  symmetry := P.symmetry

/-- A binary orthogonal sum, indexed by true and false. -/
def sum {a b : k} (P : SignedForm a s C) (Q : SignedForm b s C) :
    SignedForm (a + b) s C :=
  (directSum (t := fun j : Bool => if j then a else b)
    (fun | true => P | false => Q)).reparam (by simp)

end SignedForm

theorem HasDimension.add {a b : k} {X Y : C} (h : HasDimension a X)
    (g : HasDimension b Y) :
    HasDimension (a + b) (⨁ fun j : Bool => if j then X else Y) := by
  have t := HasDimension.biproduct (t := fun j : Bool => if j then a else b)
    (X := fun j : Bool => if j then X else Y) (fun | true => h | false => g)
  simpa using t

end CatLib.OrientedBrauer
