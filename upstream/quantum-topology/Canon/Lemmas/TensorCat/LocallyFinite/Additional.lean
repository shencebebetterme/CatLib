/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.LocallyFinite.
-/
module
/-
The Mathlib structures behind the classes of `Canon.TensorCat.Basic`.
-/
public import Canon.Lemmas.TensorCat.LocallyFinite

@[expose] public section
/-! # Structures carried by locally finite and multitensor categories -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Abelian

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [inst : Preadditive C]
  [Linear k C]

/-- A locally finite category has cokernels. -/
theorem IsLocallyFinite.hasCokernels [IsLocallyFinite k C] : HasCokernels C :=
  (IsLocallyFinite.toAbelian k C).has_cokernels

end Abelian

end TensorCat
