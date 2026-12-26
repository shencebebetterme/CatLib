/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The ribbon structure of graded vector spaces with the braiding of an abelian 3-cocycle.
-/
public import CatLib.GroupTheory.AbelianThreeCocycle.Cyclic
public import CatLib.TensorCategory.Pivotal.Ribbon
public import CatLib.TensorCategory.UnitScalar
public import CatLib.Models.GradedVec.Scalar.Braided.Laws
public import CatLib.Models.GradedVec.Scalar.Simples
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
/-! # The ribbon structure of `Vec_G^(ω,c)` -/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory.VecG
open groupCohomology

theorem id_unit_ne_zero {k : Type u} [Field k] {G : Type v} [Group G] (ω : associatorCocycles G kˣ) :
    𝟙 (𝟙_ (VecG k ω)) ≠ 0 :=
  id_single_ne_zero (ω := ω) 1

end CatLib.TensorCategory.VecG
