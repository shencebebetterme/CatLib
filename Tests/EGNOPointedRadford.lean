/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:29:00 +08:00
-/
import CatLib.HopfAlgebra.Radford.PointedGrading

open CatLib CatLib.RadfordBiproduct Coalgebra
open scoped TensorProduct
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (d : ℕ → Submodule k A) [GradedAlgebra d]
    (hε : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ d n, counit (R := k) x = 0)
    (hΔ : ∀ n : ℕ, ∀ x ∈ d n, comul (R := k) x ∈ tensorDegree d n)
    (pt : IsPointedCoalgebra k A) (cor : d 0 = coalgebraCoradicalFiltration k A 0)

example (h : MonoidAlgebra k (GroupLike k A)) :
    pointedProjection d hε hΔ pt cor (MonoidAlgebra.liftGroupLikeBialgHom h) = h :=
  pointedProjection_inclusion d hε hΔ pt cor h

#print axioms gradeZeroBialg
#print axioms range_groupLikeAlgebra
#print axioms pointedProjection
#print axioms pointedProjection_inclusion
#print axioms pointedNormalEquiv

