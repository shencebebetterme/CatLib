/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:45:28 +08:00
-/
module

public import CatLib.CategoryTheory.CStarEnd
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Positive endomorphisms of finite order -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

open scoped CFC

/-- Positive elements in a C*-algebra have no nontrivial torsion. -/
theorem torsion {A : Type*} [CStarAlgebra A] (x : A) {n : ℕ} (hn : n ≠ 0)
    (h : (star x * x) ^ n = 1) : star x * x = 1 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have p := star_mul_self_nonneg x
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e := CFC.rpow_rpow_of_exponent_nonneg (star x * x) (n : ℝ) (n : ℝ)⁻¹
    (by positivity) (by positivity) p
  rw [CFC.rpow_natCast _ _ p, h, CFC.one_rpow, mul_inv_cancel₀ hn', CFC.rpow_one _ p] at e
  exact e.symm

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

/-- An isomorphism is unitary as soon as its positive square has finite order. -/
theorem unitary_of_pow {X Y : C} (e : X ≅ Y) {n : ℕ} (hn : n ≠ 0)
    (h : End.of (e.hom ≫ dagger e.hom) ^ n = 1) : IsUnitaryIso e := by
  obtain ⟨g, hg⟩ := comp_dagger_positive e.hom
  let := endAlgebra X
  rw [hg] at h
  have eq : g ≫ dagger g = 𝟙 X := congrArg End.asHom (torsion (End.of g) hn h)
  apply (cancel_epi e.hom).mp
  exact (hg.trans eq).trans e.hom_inv_id.symm

end CatLib.CStarCategory
