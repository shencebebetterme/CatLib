/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Tannakian part of the representations of a finite supergroup.
-/
public import CatLib.FusionCategory.RepNilpotent.Inflation
public import CatLib.TwoCategory.FusionTwo.TransparentTannakian
public import CatLib.TensorCategory.FDRepDim
public import CatLib.TensorCategory.FPdimCatEquivalence

@[expose] public section
open CatLib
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
theorem FPdimCat_fdRep [CatLib.AdmitsFusion k (FDRep k G)] :
    CatLib.TensorCategory.FPdimCat k (FDRep k G) = Nat.card G := by
  have : Finite (CatLib.SimpleClass (FDRep k G)) :=
    SimpleClass.finite_of_admits k _
  have := Fintype.ofFinite (CatLib.SimpleClass (FDRep k G))
  rw [CatLib.TensorCategory.FPdimCat, finsum_eq_sum_of_fintype, ← CatLib.TensorCategory.fdRep_sum_sq_finrank k G]
  simp [CatLib.TensorCategory.FrobeniusPerron.FPdim_fdRep]

end Representations

end Checks.TannakianPart
