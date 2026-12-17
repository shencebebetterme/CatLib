/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherTracePairing
public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.TensorCategory.Pivotal.SphericalTrace

/-! # Closing a single matrix coefficient

The ribbon cut on a rank-one summand is the pairing of its covector with
the inverse rotation of its vector.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Bend the final dual factor of a vector down to its input. -/
def unbendLast {V U : C} (a : 𝟙_ C ⟶ U ⊗ (Vᘁ : C)) : V ⟶ U :=
  𝟙 V ⊗≫ a ▷ V ⊗≫ U ◁ ε_ V (Vᘁ : C) ⊗≫ 𝟙 U

/-- With the chosen dual T of V, move the final T to the beginning. -/
def rotateLastForm (p : PivotalStructure C) {V U : C} (a : 𝟙_ C ⟶ U ⊗ (Vᘁ : C)) :
    𝟙_ C ⟶ (Vᘁ : C) ⊗ U :=
  rotationCup p V ≫ (Vᘁ : C) ◁ unbendLast a

private theorem unbendLast_cup {V U : C} (a : 𝟙_ C ⟶ U ⊗ (Vᘁ : C)) :
    η_ V (Vᘁ : C) ≫ unbendLast a ▷ (Vᘁ : C) = a := by
  let T := (Vᘁ : C)
  let e := tensorRightHomEquiv (𝟙_ C) V T U
  have h : e (e.symm a) = a := e.apply_symm_apply a
  calc
    _ = e (e.symm a) := by
      dsimp only [e, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, T, unbendLast]
      monoidal
    _ = _ := h

private theorem rotateForm_coevaluation (p : PivotalStructure C) (T : C) :
    rotateForm p T (Tᘁ : C) (η_ T (Tᘁ : C)) = rotationCup p T := by
  calc
    _ = rotationCup p T ⊗≫ ((Tᘁ : C) ◁ η_ T (Tᘁ : C) ⊗≫ ε_ T (Tᘁ : C) ▷ (Tᘁ : C)) ▷ T ⊗≫
        𝟙 ((Tᘁ : C) ⊗ T) := by dsimp only [rotateForm, rotateFormWith]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A reverse rotation followed by a forward rotation restores the vector. -/
theorem rotateForm_rotateLast (p : PivotalStructure C) (hp : p.iso.app (𝟙_ C) = doubleDualUnit)
    {V U : C} (a : 𝟙_ C ⟶ U ⊗ (Vᘁ : C)) :
    rotateForm p (Vᘁ : C) U (rotateLastForm p a) = a := by
  let T := (Vᘁ : C)
  let B := (Tᘁ : C)
  let x : V ≅ B := p.iso.app V
  let y : T ≅ (Bᘁ : C) := p.iso.app T
  have dual : y = (dualIso x).symm := Iso.ext (pivotal_dual_component p hp V)
  have cup : rotationCup p T ≫ x.inv ▷ T = η_ V T := by
    change (η_ B (Bᘁ : C) ≫ B ◁ y.inv) ≫ x.inv ▷ T = _
    rw [dual]
    change (η_ B (Bᘁ : C) ≫ B ◁ x.homᘁ) ≫ x.inv ▷ T = _
    rw [coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  have step : rotateForm p T V (rotationCup p V) = η_ V T := by
    change rotateForm p T V (η_ T B ≫ T ◁ x.inv) = _
    rw [rotateForm_natural_rest, rotateForm_coevaluation, cup]
  unfold rotateLastForm
  rw [rotateForm_natural_rest, step, unbendLast_cup]

section Fusion
variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
open CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Matched closures in the complex fusion category used for the rotation calculation. -/
theorem sphericalTrace (p : PivotalStructure C) (hs : p.IsSpherical) (V : C) (f : V ⟶ V) :
    pivotalEndTrace p f = rotationCup p V ≫ (Vᘁ : C) ◁ f ≫ ε_ V (Vᘁ : C) :=
  p.isTraceSpherical_of_isSpherical ℂ hs f

/-- Closing one vector and covector in the word test gives their ordinary
pairing, with the vector rotated backwards. -/
theorem wordRotationTest_rankOne (p : PivotalStructure C) (hs : p.IsSpherical)
    (V : C) {S U : C} (tail : S ⟶ U ⊗ (Vᘁ : C)) (head : (Vᘁ : C) ⊗ U ⟶ S)
    (a : 𝟙_ C ⟶ S) (b : S ⟶ 𝟙_ C) :
    pivotalEndTrace p ((V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) ≫ wordRotationTest V tail head) =
      rotateLastForm p (a ≫ tail) ≫ head ≫ b := by
  let T := (Vᘁ : C)
  let h := unbendLast (a ≫ tail)
  let B := head ≫ b
  let g : U ⟶ V := 𝟙 U ⊗≫ η_ V T ▷ U ⊗≫ V ◁ B ⊗≫ 𝟙 V
  have mate : T ◁ g ≫ ε_ V T = B := by
    calc
      _ = 𝟙 _ ⊗≫ (T ◁ η_ V T) ▷ U ⊗≫ ((T ⊗ V) ◁ B ≫ ε_ V T ▷ (𝟙_ C)) ⊗≫ 𝟙 (𝟙_ C) := by
        dsimp only [g]; monoidal
      _ = 𝟙 _ ⊗≫ (T ◁ η_ V T ⊗≫ ε_ V T ▷ T) ▷ U ⊗≫ B := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  let i := V ◁ b ≫ (ρ_ V).hom
  let j := (λ_ V).inv ≫ a ▷ V ≫ wordRotationTest V tail head
  have cut : pivotalEndTrace p (i ≫ j) = pivotalEndTrace p (h ≫ g) := by
    rw [pivotalEndTrace_cyclic]
    apply congrArg (pivotalEndTrace p)
    dsimp only [i, j, h, g, unbendLast, wordRotationTest, B, T]
    monoidal
  calc
    _ = pivotalEndTrace p (i ≫ j) := by simp [i, j]
    _ = _ := by
      rw [cut, sphericalTrace p hs, whiskerLeft_comp, Category.assoc, mate]
      change _ = (rotationCup p V ≫ T ◁ h) ≫ B
      rw [Category.assoc]

end Fusion
end CatLib
