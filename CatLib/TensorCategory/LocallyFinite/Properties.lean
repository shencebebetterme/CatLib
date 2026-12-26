/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.LocallyFinite.
-/
module
/-
The Mathlib structures behind the classes of `CatLib.TensorCategory.Existence`.
-/
public import CatLib.TensorCategory.Existence

@[expose] public section
open CatLib
/-! # Structures carried by locally finite and multitensor categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Abelian

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [inst : Preadditive C]
  [Linear k C]

/-- A locally finite category has cokernels. -/
theorem _root_.CatLib.AdmitsLocallyFinite.hasCokernels [AdmitsLocallyFinite k C] : HasCokernels C :=
  (AdmitsLocallyFinite.toAbelian k C).has_cokernels

end Abelian

end CatLib.TensorCategory
