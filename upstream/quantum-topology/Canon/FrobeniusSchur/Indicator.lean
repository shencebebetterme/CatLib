/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.BraidRep.Basic
public import Canon.TensorCat.Pivotal
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # Frobenius–Schur indicators and the Frobenius–Schur exponent -/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `V^{⊗n} ⊗ V ≅ V ⊗ V^{⊗n}` made of associators and unitors only. -/
def tensorPowShift (V : C) : (n : ℕ) → (tensorPow V n ⊗ V ≅ V ⊗ tensorPow V n)
  | 0 => λ_ V ≪≫ (ρ_ V).symm
  | n + 1 => α_ V (tensorPow V n) V ≪≫ whiskerLeftIso V (tensorPowShift V n)

variable [RightRigidCategory C] [PivotalCategoryB C]

end Rotate

end FrobeniusSchur
