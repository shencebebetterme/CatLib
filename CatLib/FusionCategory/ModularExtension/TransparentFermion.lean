/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.InversePairing
public import CatLib.Modular.FermionCentralizer
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open CatLib
/-! # Transparent fermions -/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonStructure C] [IsFusionCategory ℂ C] {f : C}

namespace IsFermion

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f) (hc : muegerCentre C f)

include hpos hf hc

/-- Tensoring with a transparent fermion reaches no object with the same twist. -/
theorem isEmpty_tensor_iso_of_twistScalar_eq (X Y : C) [Simple X] [Simple Y]
    (hY : twistScalar ℂ Y = twistScalar ℂ X) : ¬ Nonempty (X ⊗ f ≅ Y) := by
  rintro ⟨e⟩
  have : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  have := hf.simple
  have := hf.isInvertibleObject.simple_tensor_right X
  have h := endScalar_catTrace_twist_tensor (k := ℂ) X f
  rw [endScalar_catTrace_twist, qdim_tensor, hf.qdim_eq_one hpos, mul_one,
    hopfLinkScalar_of_centralizes ℂ ((muegerCentre_iff.1 hc X).symm), hf.qdim_eq_one hpos,
    hf.twistScalar_eq hpos, twistScalar_congr e, hY] at h
  have h' : (2 : ℂ) * (twistScalar ℂ X * qdim ℂ X) = 0 := by linear_combination h
  exact mul_ne_zero two_ne_zero (mul_ne_zero (twistScalar_ne_zero X) (qdim_simple_ne_zero X)) h'

/-- A transparent fermion moves every simple object. -/
theorem isEmpty_tensor_iso (X : C) [Simple X] : ¬ Nonempty (X ⊗ f ≅ X) :=
  hf.isEmpty_tensor_iso_of_twistScalar_eq hpos hc X X rfl

end IsFermion

end CatLib.FusionCategory
