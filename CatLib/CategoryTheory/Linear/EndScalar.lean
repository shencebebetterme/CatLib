/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Scalar extraction for linear categories, including hom categories of bicategories.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section
/-!
# The scalar of an endomorphism

In a `k`-linear category, an endomorphism `f` of an object `X` whose endomorphism ring is the
ground field (the unit object of a tensor category, a simple object of a fusion category over
an algebraically closed field) is a scalar multiple `a • 𝟙 X` of the identity for exactly one
`a : k`.  `CatLib.endScalar k f` is that `a`.
-/

universe w v u

namespace CatLib

open CategoryTheory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

open Classical in
/-- The scalar by which an endomorphism `f : X ⟶ X` acts: the unique `a : k` with
`a • 𝟙 X = f`.  When there is no such `a`, or more than one (which happens only for a zero
object), the value is `0`. -/
noncomputable def endScalar {X : C} (f : X ⟶ X) : k :=
  if h : ∃! a : k, a • 𝟙 X = f then h.choose else 0

/-- The scalar of `a • 𝟙 X` is `a`, on an object whose identity is not zero. -/
theorem endScalar_smul_id {X : C} (hX : 𝟙 X ≠ 0) (a : k) : endScalar k (a • 𝟙 X) = a := by
  have h : ∃! b : k, b • 𝟙 X = a • 𝟙 X := ⟨a, rfl, fun b hb => smul_left_injective k hX hb⟩
  unfold endScalar
  rw [dite_eq_left h]
  exact smul_left_injective k hX h.choose_spec.1

/-- The scalar of the zero endomorphism is `0`, on every object. -/
theorem endScalar_zero (X : C) : endScalar k (0 : X ⟶ X) = 0 := by
  by_cases hX : 𝟙 X = 0
  · have h : ¬ ∃! b : k, b • 𝟙 X = 0 := by
      rintro ⟨b, -, hb⟩
      have h0 := hb 0 (by simp)
      have h1 := hb 1 (by simp [hX])
      exact zero_ne_one (h0.trans h1.symm)
    unfold endScalar
    rw [dite_eq_right h]
  · simpa using endScalar_smul_id k hX 0

/-- An endomorphism that is a scalar multiple of the identity is the multiple by its scalar. -/
theorem endScalar_smul_self {X : C} {f : X ⟶ X} (h : ∃ a : k, a • 𝟙 X = f) :
    endScalar k f • 𝟙 X = f := by
  obtain ⟨a, rfl⟩ := h
  by_cases hX : 𝟙 X = 0
  · simp [hX]
  · rw [endScalar_smul_id k hX]

/-- Two endomorphisms, possibly of different objects, that are the same multiples of the
identity have the same scalar. -/
theorem endScalar_eq_of_forall_iff {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y}
    (h : ∀ a : k, a • 𝟙 X = f ↔ a • 𝟙 Y = g) : endScalar k f = endScalar k g := by
  have hiff : (∃! a : k, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 Y = g := existsUnique_congr h
  unfold endScalar
  by_cases hf : ∃! a : k, a • 𝟙 X = f
  · rw [dite_eq_left hf, dite_eq_left (hiff.mp hf)]
    exact (hiff.mp hf).unique ((h _).mp hf.choose_spec.1) (hiff.mp hf).choose_spec.1
  · rw [dite_eq_right hf, dite_eq_right (mt hiff.mpr hf)]

/-- The scalar of an endomorphism is transported by isomorphisms: if `e : X ≅ Y` intertwines
`f : X ⟶ X` and `g : Y ⟶ Y`, they have the same scalar. -/
theorem endScalar_eq_of_iso {X Y : C} (e : X ≅ Y) {f : X ⟶ X} {g : Y ⟶ Y}
    (h : f ≫ e.hom = e.hom ≫ g) : endScalar k f = endScalar k g := by
  refine endScalar_eq_of_forall_iff k fun a => ⟨?_, ?_⟩
  · rintro rfl
    have : g = e.inv ≫ (a • 𝟙 X) ≫ e.hom := by rw [h, e.inv_hom_id_assoc]
    rw [this]
    simp
  · rintro rfl
    have : f = (e.hom ≫ (a • 𝟙 Y)) ≫ e.inv := by rw [← h, Category.assoc, e.hom_inv_id,
      Category.comp_id]
    rw [this]
    simp

/-- The scalar of a natural endomorphism of the identity functor is the same on isomorphic
objects. -/
theorem endScalar_app_eq_of_iso (θ : 𝟭 C ⟶ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    endScalar k (θ.app X) = endScalar k (θ.app Y) :=
  endScalar_eq_of_iso k e (by simpa using (θ.naturality e.hom).symm)

/-- The scalar of the identity is `1`, on an object whose identity is not zero. -/
theorem endScalar_id {X : C} (hX : 𝟙 X ≠ 0) : endScalar k (𝟙 X) = 1 := by
  simpa using endScalar_smul_id k hX 1

variable {X : C}

/-- A nonscalar map has scalar value zero. -/
theorem endScalar_of_forall_ne {f : X ⟶ X} (h : ∀ c : k, f ≠ c • 𝟙 X) : endScalar k f = 0 := by
  rw [endScalar, dite_eq_right]
  rintro ⟨c, hc, -⟩
  exact h c hc.symm

/-- Scalar extraction on a zero object is zero. -/
theorem endScalar_of_id_eq_zero (hX : 𝟙 X = 0) (f : X ⟶ X) : endScalar k f = 0 := by
  have hf : f = 0 := by rw [← Category.id_comp f, hX, zero_comp]
  rw [hf, endScalar_zero]

/-- Scaling commutes with extraction, even on objects with nonscalar endomorphisms. -/
@[simp]
theorem endScalar_smul (c : k) (φ : X ⟶ X) : endScalar k (c • φ) = c * endScalar k φ := by
  by_cases hg : 𝟙 X = 0
  · rw [endScalar_of_id_eq_zero k hg, endScalar_of_id_eq_zero k hg, mul_zero]
  by_cases hφ : ∃ d : k, φ = d • 𝟙 X
  · obtain ⟨d, rfl⟩ := hφ
    rw [smul_smul, endScalar_smul_id k hg, endScalar_smul_id k hg]
  · rw [endScalar_of_forall_ne k fun d hd => hφ ⟨d, hd⟩, mul_zero]
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      simpa using endScalar_smul_id k hg 0
    · refine endScalar_of_forall_ne k fun d hd => hφ ⟨c⁻¹ * d, ?_⟩
      rw [← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hc, one_smul]

end CatLib
