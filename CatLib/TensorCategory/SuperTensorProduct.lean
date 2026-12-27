/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.AlgebraTensor
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.LocalModule.Braided
public import CatLib.TensorCategory.ProdBraided
public import CatLib.TensorCategory.SuperVec
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # The tensor product of braided fusion categories over super vector spaces -/

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits groupCohomology

/-- The odd line of the category `sVec` of super vector spaces over `k`: the super vector
space with one basis vector, of odd degree. -/
abbrev SuperVec.fermionLine (k : Type w) [Field k] : (SuperVec k).1 :=
  VecG.single k (AbelianThreeCocycle.associator (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)

end CatLib.TensorCategory
