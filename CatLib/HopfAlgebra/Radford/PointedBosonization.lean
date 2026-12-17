/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:54:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Bosonization
public import CatLib.HopfAlgebra.Radford.BraidedHopf
public import CatLib.HopfAlgebra.Radford.PointedGrading

/-! # Bosonization at the grouplikes of a coradically graded pointed Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra MonoidAlgebra

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
local notation "i" => liftGroupLikeBialgHom (R := k) (A := A)

variable (d : ℕ → Submodule k A) [GradedAlgebra d]
    (hε : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ d n, counit (R := k) x = 0)
    (hΔ : ∀ n : ℕ, ∀ x ∈ d n, comul (R := k) x ∈ tensorDegree d n)
    (pt : IsPointedCoalgebra k A) (cor : d 0 = coalgebraCoradicalFiltration k A 0)

/-- In a coradically graded pointed Hopf algebra, multiplication is the Hopf
algebra equivalence from the bosonization by its own group of grouplikes. -/
def pointedBosonizationEquiv :
    Bosonization i (pointedProjection d hε hΔ pt cor) (pointedProjection_inclusion d hε hΔ pt cor) ≃ₐc[k] A :=
  bosonizationEquiv i _ _

/-- The braided Hopf algebra in the coradically graded pointed case of EGNO 8.25.5. -/
def pointedBraidedHopfAlgebra :
    let π := pointedProjection d hε hΔ pt cor
    let s := pointedProjection_inclusion d hε hΔ pt cor
    letI : Coalgebra k (rangeAlgebra i π s) := coalgebra i π s
    YetterDrinfeld.BraidedHopfAlgebra k (MonoidAlgebra k (GroupLike k A)) (rangeAlgebra i π s) :=
  braidedHopfAlgebra i _ _

end CatLib.RadfordBiproduct

