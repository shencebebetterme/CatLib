/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.SuperVector
public import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
public import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
public import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency
public import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
/-! # Modular categories with a fermion centralized only by super vector spaces -/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- A fermion is invertible. -/
theorem IsFermion.isInvertibleObject {f : C} (hf : IsFermion f) : IsInvertibleObject f :=
  ⟨f, hf.tensor_self, hf.tensor_self⟩

variable [RibbonCategory C] [IsFusionCategory ℂ C] {f : C}

namespace IsFermion

/-- With positive dimensions a fermion has dimension one. -/
theorem qdim_eq_one [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C) (hf : IsFermion f) :
    qdim ℂ f = 1 := by
  have := hf.simple
  obtain ⟨e⟩ := hf.tensor_self
  exact hpos.qdim_eq_one_of_sq f (by rw [sq, ← qdim_tensor, qdim_congr e, qdim_tensorUnit])

/-- With positive dimensions a fermion has twist `-1`. -/
theorem twistScalar_eq [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C) (hf : IsFermion f)
    [Simple f] : twistScalar ℂ f = -1 := by
  obtain ⟨e⟩ := hf.tensor_self
  have h := endScalar_catTrace_braiding (k := ℂ) f
  rw [hf.braiding_self, ← neg_one_smul ℂ (𝟙 (f ⊗ f)), catTrace_eq_smul_qdim, qdim_congr e,
    qdim_tensorUnit, hf.qdim_eq_one hpos, mul_one, mul_one] at h
  exact h.symm

/-- A fermion is not the unit. -/
theorem not_nonempty_iso_unit [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C)
    (hf : IsFermion f) : ¬ Nonempty (f ≅ 𝟙_ C) := by
  rintro ⟨e⟩
  have := hf.simple
  have := simple_unit ℂ (C := C)
  have h := twistScalar_congr (k := ℂ) e
  rw [hf.twistScalar_eq hpos, twistScalar_tensorUnit] at h
  norm_num at h

variable [Finite (SimpleClass C)]

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f)
  (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))

include hpos hf hcent

variable [Simple f]

end IsFermion

end Canon
