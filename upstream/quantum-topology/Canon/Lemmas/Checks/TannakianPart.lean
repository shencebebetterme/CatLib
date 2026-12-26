/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Tannakian part of the representations of a finite supergroup.
-/
public import Canon.Lemmas.Checks.RepNilpotent.Inflation
public import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
public import Canon.Lemmas.TensorCat.FDRepDim
public import Canon.Lemmas.TensorCat.FPdimCatEquivalence

@[expose] public section
/-! # The Tannakian part of the representations of a finite supergroup -/

open CategoryTheory MonoidalCategory

universe w v u

namespace Checks.TannakianPart

section Representations

open Module

variable (k : Type w) [Field k] [IsAlgClosed k] (G : Type w) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

/-- The Frobenius-Perron dimension of the category of representations of a finite group is the
order of the group. -/
theorem FPdimCat_fdRep [TensorCat.IsFusion k (FDRep k G)] :
    TensorCat.FPdimCat k (FDRep k G) = Nat.card G := by
  have : Finite (TensorCat.SimpleClass (FDRep k G)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (TensorCat.SimpleClass (FDRep k G))
  rw [TensorCat.FPdimCat, finsum_eq_sum_of_fintype, ← TensorCat.fdRep_sum_sq_finrank k G]
  simp [TensorCat.FrobeniusPerron.FPdim_fdRep]

end Representations

end Checks.TannakianPart
