/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SecondIndicatorTrace
public import CatLib.FusionCategory.Indicators.FrobeniusSchur

/-! # Closing two rotations on the one-dimensional space of forms

A self-duality e determines a vector in V* ⊗ V* and its dual functional.
The pivotal dimension normalizes their composite to the identity of the
unit. Rotating their rank-one projection leaves e and its inverse on the
two strands, so its normalized closure is the Frobenius–Schur sign.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Bending a form V → V* produces an invariant vector in V* ⊗ V*. -/
def formCup {V : C} (f : V ⟶ (Vᘁ : C)) : 𝟙_ C ⟶ (Vᘁ : C) ⊗ (Vᘁ : C) :=
  η_ V (Vᘁ) ≫ f ▷ (Vᘁ : C)

/-- A map V* → V** gives the dual functional on V* ⊗ V*. -/
def formCap {V : C} (g : (Vᘁ : C) ⟶ (doubleDual C).obj V) : (Vᘁ : C) ⊗ (Vᘁ : C) ⟶ 𝟙_ C :=
  g ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)

/-- Rotating a map supported on a single pair of forms opens its two
strands to give the tensor product of the original maps. -/
theorem rotateEndValue_forms (p : PivotalStructure C) {V : C} (f : V ⟶ (Vᘁ : C))
    (g : (Vᘁ : C) ⟶ (doubleDual C).obj V) :
    let T := (Vᘁ : C)
    rotateEndValue p T (V ◁ formCap g ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ formCup f ▷ V) =
      f ⊗ₘ (g ≫ p.iso.inv.app V) := by
  intro T
  let D := (Tᘁ : C)
  let b := formCap g
  let a := formCup f
  let cupHom := tensorRightHomEquiv (𝟙_ C) V T T
  have cup : cupHom ((λ_ V).hom ≫ f) = a := by
    dsimp only [cupHom, tensorRightHomEquiv, Equiv.coe_fn_mk, a, formCup]
    monoidal
  have snake : (λ_ V).inv ≫ a ▷ V ≫ (α_ T T V).hom ≫ T ◁ ε_ V T ≫ (ρ_ T).hom = f := by
    change (λ_ V).inv ≫ cupHom.symm a = _
    rw [← cup, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  let bend := tensorRightHomEquiv (V ⊗ T) T D T
  have opened : (α_ V T T).hom ≫ (V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) ≫
      (α_ T T V).hom ≫ T ◁ ε_ V T ≫ (ρ_ T).hom = bend.symm (f ⊗ₘ g) := by
    simp only [Category.assoc, snake]
    rw [← rightUnitor_naturality f, whisker_exchange_assoc]
    dsimp only [bend, b, formCap, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, D, T]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal
  change bend _ ≫ T ◁ p.iso.inv.app V = _
  rw [opened, Equiv.apply_symm_apply]
  simp [MonoidalCategory.tensorHom_def, Category.assoc, whiskerLeft_comp, T]

/-- Closing the unnormalized vector and functional gives the quantum
trace of their composite. -/
theorem formCup_cap {V : C} (f : V ⟶ (Vᘁ : C)) (g : (Vᘁ : C) ⟶ (doubleDual C).obj V) :
    formCup f ≫ formCap g = (leftQuantumTrace (f ≫ g)).asHom := by
  simp [formCup, formCap, leftQuantumTrace, comp_whiskerRight, Category.assoc]

/-- Closing the two exchanged strands is the quantum trace of the
self-dual lift. -/
theorem closure_selfDualLift {V : C} (e : V ≅ (Vᘁ : C)) :
    η_ V (Vᘁ) ≫ (e.hom ⊗ₘ e.inv) ≫ ε_ V (Vᘁ) = (leftQuantumTrace (selfDualLift e).hom).asHom := by
  change _ = η_ V (Vᘁ) ≫ (e.hom ≫ e.invᘁ) ▷ (Vᘁ : C) ≫ _
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, comp_whiskerRight, rightAdjointMate_comp_evaluation]

end Rigid


section Fusion
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- Evaluating the rotated projection onto the invariant line in V* ⊗ V*
gives the second indicator of the self-dual simple V. -/
theorem exists_normalized_indicator_forms (p : PivotalStructure C) {V : C} [Simple V]
    (e : V ≅ (Vᘁ : C)) :
    let T := (Vᘁ : C)
    ∃ (a : 𝟙_ C ⟶ T ⊗ T) (b : T ⊗ T ⟶ 𝟙_ C), a ≫ b = 𝟙 _ ∧
      η_ V T ≫ rotateEndValue p T (V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) ≫ ε_ V T =
        secondIndicator p V • 𝟙 (𝟙_ C) := by
  intro T
  let g : T ⟶ (doubleDual C).obj V := e.inv ≫ p.iso.hom.app V
  let a := formCup e.hom
  let b := formCap g
  let d := pivotalDimension ℂ p V
  let s := quantumDimension ℂ (selfDualLift e).hom
  have hd : d ≠ 0 := simple_quantumDimension_ne_zero (X := V) ℂ (p.iso.app V)
  have pair : a ≫ b = d • 𝟙 (𝟙_ C) := by
    change formCup e.hom ≫ formCap g = _
    rw [formCup_cap, show e.hom ≫ g = p.iso.hom.app V from e.hom_inv_id_assoc _]
    exact quantumDimension_asHom ℂ _
  have exchanged : η_ V T ≫ rotateEndValue p T (V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) ≫ ε_ V T =
      s • 𝟙 (𝟙_ C) := by
    rw [show rotateEndValue p T _ = _ from rotateEndValue_forms p e.hom g]
    have cancel : g ≫ p.iso.inv.app V = e.inv := by simp [g]
    rw [cancel, closure_selfDualLift]
    exact quantumDimension_asHom ℂ _
  obtain ⟨c, hc, ht⟩ := selfDualSimple_indicator_sign p V e
  have fs : secondIndicator p V = c := by
    have dim : Module.finrank ℂ (V ⟶ (Vᘁ : C)) = 1 :=
      (Linear.homCongr ℂ (Iso.refl V) e.symm).finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ V)
    have h : pivotalTranspose p V = c • LinearMap.id := LinearMap.ext ht
    simp [secondIndicator, h, LinearMap.trace_id, dim]
  have sc : p.iso.hom.app V = c • (selfDualLift e).hom := by
    have h := (ht e.hom) =≫ (dualIso e).inv
    change (p.iso.hom.app V ≫ (dualIso e).hom) ≫ (dualIso e).inv = _ at h
    simpa [selfDualLift, Linear.smul_comp] using h
  have ratio : d⁻¹ * s = c := by
    have ds : d = c * s := by
      change quantumDimensionLinear ℂ V (p.iso.hom.app V) = _
      rw [sc, map_smul]
      rfl
    rcases hc with rfl | rfl
    · simp at ds; rw [← ds, inv_mul_cancel₀ hd]
    · simp at ds
      have neg : s = -d := by rw [ds, neg_neg]
      rw [neg, mul_neg, inv_mul_cancel₀ hd]
  refine ⟨a, d⁻¹ • b, ?_, ?_⟩
  · rw [Linear.comp_smul, pair, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · have scale (z : ℂ) : rotateEndValue p T
        (V ◁ (z • b) ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) =
        z • rotateEndValue p T (V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) := by
      simp [rotateEndValue, tensorRightHomEquiv, Linear.comp_smul, Linear.smul_comp]
    rw [scale, Linear.smul_comp, Linear.comp_smul, exchanged, smul_smul, ratio, fs]
end Fusion

end CatLib
