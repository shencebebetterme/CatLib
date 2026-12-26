/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.TensorPower
public import CatLib.FusionCategory.Unitarity.Spherical
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RepresentationTheory.Basic

@[expose] public section
open CatLib
/-! # Inner products on spaces of morphisms of a unitary category -/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C) {W Y : C} [HasScalarEnd ℂ Y]

/-- The scalar of `f† g`. -/
def homForm (f g : W ⟶ Y) : ℂ := endScalar ℂ (U.dagger f ≫ g)

/-- The form of the dagger is additive in the second variable. -/
theorem homForm_add_right (f g h : W ⟶ Y) :
    U.homForm f (g + h) = U.homForm f g + U.homForm f h := by
  simp [homForm, Preadditive.comp_add]

/-- The form of the dagger is linear in the second variable. -/
theorem homForm_smul_right (z : ℂ) (f g : W ⟶ Y) :
    U.homForm f (z • g) = z * U.homForm f g := by
  simp [homForm, Linear.comp_smul]

/-- The form of the dagger is Hermitian. -/
theorem conj_homForm (f g : W ⟶ Y) : conj (U.homForm f g) = U.homForm g f := by
  have h := congrArg U.dagger (HasScalarEnd.smul_id (k := ℂ) (U.dagger f ≫ g))
  have h1 : U.dagger (𝟙 Y) = 𝟙 Y := by
    have := U.dagger_comp (U.dagger (𝟙 Y)) (𝟙 Y)
    rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at this
    exact this.symm
  rw [U.smul, h1, U.dagger_comp, U.dagger_dagger] at h
  exact (HasScalarEnd.endScalar_eq_iff.2 h.symm).symm

/-- The form of the dagger is additive in the first variable. -/
theorem homForm_add_left (f g h : W ⟶ Y) :
    U.homForm (f + g) h = U.homForm f h + U.homForm g h := by
  simp [homForm, U.add, Preadditive.add_comp]

/-- The form of the dagger is conjugate linear in the first variable. -/
theorem homForm_smul_left (z : ℂ) (f g : W ⟶ Y) :
    U.homForm (z • f) g = conj z * U.homForm f g := by
  simp [homForm, U.smul, Linear.smul_comp]

/-- The form of the dagger takes real values on the diagonal. -/
theorem homForm_self_im (f : W ⟶ Y) : (U.homForm f f).im = 0 :=
  Complex.conj_eq_iff_im.1 (U.conj_homForm f f)

/-- The form of the dagger has no isotropic vectors. -/
theorem eq_zero_of_homForm_self {f : W ⟶ Y} (h : (U.homForm f f).re = 0) : f = 0 := by
  refine U.eq_zero_of_dagger_comp_self f ?_
  rw [← HasScalarEnd.smul_id (k := ℂ) (U.dagger f ≫ f),
    show endScalar ℂ (U.dagger f ≫ f) = 0 from Complex.ext h (U.homForm_self_im f), zero_smul]

/-- The form of the dagger is definite: a Hermitian form without isotropic vectors is. -/
theorem exists_sign_homForm (W Y : C) [HasScalarEnd ℂ Y] :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ f : W ⟶ Y, f ≠ 0 → 0 < c * (U.homForm f f).re := by
  by_cases hneg : ∀ f : W ⟶ Y, f ≠ 0 → (U.homForm f f).re < 0
  · exact ⟨-1, Or.inr rfl, fun f hf => by linarith [hneg f hf]⟩
  push Not at hneg
  obtain ⟨f, hf, hf0⟩ := hneg
  have hpos : 0 < (U.homForm f f).re :=
    lt_of_le_of_ne hf0 fun h => hf (U.eq_zero_of_homForm_self h.symm)
  refine ⟨1, Or.inl rfl, fun g hg => ?_⟩
  rw [one_mul]
  by_contra! hle
  have hgneg : (U.homForm g g).re < 0 :=
    lt_of_le_of_ne hle fun h => hg (U.eq_zero_of_homForm_self h)
  set a := (U.homForm f f).re
  set b := (U.homForm f g).re
  set e := (U.homForm g g).re
  -- a real zero of `t ↦ re (f + t g)† (f + t g)`
  have hq : ∀ t : ℝ, (U.homForm (f + (t : ℂ) • g) (f + (t : ℂ) • g)).re =
      a + 2 * t * b + t * t * e := fun t => by
    have hs : (U.homForm g f).re = b := by rw [← U.conj_homForm f g, Complex.conj_re]
    simp only [U.homForm_add_left, U.homForm_add_right, U.homForm_smul_left,
      U.homForm_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, hs]
    ring
  have hd : 0 ≤ b ^ 2 - a * e := by nlinarith
  let t : ℝ := (-b - Real.sqrt (b ^ 2 - a * e)) / e
  have ht : a + 2 * t * b + t * t * e = 0 := by
    have hs := Real.sq_sqrt hd
    have he : e ≠ 0 := hgneg.ne
    simp only [t]
    field_simp
    linear_combination hs
  have h0 := U.eq_zero_of_homForm_self ((hq t).trans ht)
  have hfg : f = -((t : ℂ) • g) := eq_neg_of_add_eq_zero_left h0
  have : a = t * t * e := by
    simp only [a, hfg, ← neg_smul, U.homForm_smul_left, U.homForm_smul_right, map_neg,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, Complex.re_ofReal_mul]
    ring
  nlinarith [mul_self_nonneg t]

end MonoidalUnitaryStructure

end CatLib.FusionCategory

end
