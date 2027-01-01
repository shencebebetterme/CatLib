/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:28:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WeilReduction

/-! # A separating family of coefficient quotients
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem series_algebraic : Algebra.IsAlgebraic (Series ℓ) (SeriesClosure ℓ) :=
  IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic (FractionRing (Series ℓ)) (SeriesClosure ℓ))

def seriesValuation : ValuationSubring (SeriesClosure ℓ) :=
  (exists_factor_valuationRing (seriesMap ℓ)).choose

theorem series_dominates (x : Series ℓ) :
    algebraMap (Series ℓ) (SeriesClosure ℓ) x ∈ seriesValuation ℓ :=
  (exists_factor_valuationRing (seriesMap ℓ)).choose_spec.choose x

def seriesOrder : Subalgebra (Series ℓ) (SeriesClosure ℓ) :=
  dominatingOrder (seriesValuation ℓ) (series_dominates ℓ)

theorem series_local : IsLocalHom (algebraMap (Series ℓ) (seriesOrder ℓ)) :=
  (exists_factor_valuationRing (seriesMap ℓ)).choose_spec.choose_spec

abbrev seriesCut (n : ℕ) := seriesOrder ℓ ⧸ cutIdeal (seriesOrder ℓ) n
abbrev seriesReduce (n : ℕ) := cutMap (seriesOrder ℓ) n

theorem series_separated {x y : seriesOrder ℓ}
    (h : ∀ n, seriesReduce ℓ n x = seriesReduce ℓ n y) : x = y := by
  have := series_algebraic ℓ
  exact cut_separates seriesMap_injective (series_local ℓ) h

end CatLib.Frobenius.Deformation
