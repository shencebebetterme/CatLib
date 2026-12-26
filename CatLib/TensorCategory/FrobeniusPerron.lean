/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Frobenius–Perron dimensions of objects and of a fusion category.
-/
public import CatLib.RingTheory.FrobeniusPerronDim
public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open CatLib
/-! # Frobenius–Perron dimensions of objects and fusion categories

The object dimension is defined on the Grothendieck ring. This lets us use it
even before choosing duals or a field. In the split fusion case
`fusionFPDim_eq_spectralRadius` computes it on the fusion matrix.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Object

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- EGNO §§3.3, 4.5. The largest nonnegative eigenvalue of multiplication
by the class of `X` on the real Grothendieck ring. We use the supremum,
which gives zero for an empty or unbounded set of nonnegative eigenvalues. -/
noncomputable def FPdim (X : C) : ℝ :=
  ZPlusRingB.perronEigenvalue (GrothendieckRing.of X)

end Object

end CatLib.TensorCategory

namespace CatLib
open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The object dimension in a linear category over a specified field.
It depends only on the class of the object, independently of the scalar action. -/
noncomputable abbrev fusionFPDim (k : Type w) [Field k] [Linear k C] (X : C) : ℝ :=
  TensorCategory.FPdim X

/-- EGNO 6.1.8. In a split fusion category the total dimension is the sum
of the squares of simple dimensions. The finite sum needs no enumeration. -/
noncomputable def fusionGlobalFPDim (k : Type w) [Field k] [Linear k C] : ℝ :=
  ∑ᶠ i : SimpleClass C, fusionFPDim k i.rep ^ 2

/-- Compute the total dimension in any enumeration of the simple classes. -/
theorem fusionGlobalFPDim_eq_sum (k : Type w) [Field k] [Linear k C] [Fintype (SimpleClass C)] :
    fusionGlobalFPDim (C := C) k = ∑ i : SimpleClass C, fusionFPDim k i.rep ^ 2 :=
  finsum_eq_sum_of_fintype _

end CatLib
