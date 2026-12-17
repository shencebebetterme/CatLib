/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Modular data and their integral row rings -/

@[expose] public section

namespace CatLib

/-- A modular datum on finite labels `I` over `k` (§8.17.1). The rows of `S`, divided
columnwise by the quantum dimensions, constitute an integral based ring inside the
pointwise function ring. The last two equations are the book's projective modular-group
relations. Diagonal twists and the S-matrix act invertibly. -/
structure ModularDatum (k I : Type*) [Field k] [Fintype I] [DecidableEq I] where
  /-- The distinguished label traditionally denoted by zero. -/
  vacuum : I
  /-- The unnormalized S-matrix. -/
  S : Matrix I I k
  /-- Eigenvalues of the diagonal matrix T. -/
  T : I → kˣ
  /-- Interchanging the two simple labels preserves the entry of S. -/
  symmetric : S.IsSymm
  /-- Every quantum dimension is nonzero. -/
  dim_ne_zero (i : I) : S vacuum i ≠ 0
  /-- The vacuum has quantum dimension one. -/
  dim_vacuum : S vacuum vacuum = 1
  /-- The subring generated additively by the normalized rows, with pointwise multiplication. -/
  rowRing : Subring (I → k)
  /-- The normalized rows are the distinguished integral basis of this ring. -/
  based : BasedRingData I rowRing
  /-- Identify the basis as functions on the labels. -/
  basis_apply (i j : I) : (based.basis i).val j = S i j / S vacuum j
  /-- A label and its dual have equal quantum dimension. -/
  dim_dual (i : I) : S vacuum (based.dual i) = S vacuum i
  /-- The matrix S represents an invertible operator on functions. -/
  invertible_S : IsUnit S
  /-- T acts trivially on the vacuum. -/
  T_vacuum : T vacuum = 1
  /-- The projective scalar in the cubic relation may be any nonzero scalar. -/
  cubic : ∃ t : kˣ, (S * Matrix.diagonal (fun i => (T i : k))) ^ 3 = (t : k) • (S ^ 2)
  /-- Squaring S gives an operator that commutes with T. -/
  commute_sq : Commute (S ^ 2) (Matrix.diagonal fun i => (T i : k))

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- The normalized vacuum row of `D` is the constant function one, hence the ring unit. -/
theorem ModularDatum.vacuum_basis (D : ModularDatum k I) : D.based.basis D.vacuum = 1 := by
  apply Subtype.ext
  funext i
  simp [D.basis_apply, D.dim_ne_zero]

end CatLib
