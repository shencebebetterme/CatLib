/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:21:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorIntegralSum
public import CatLib.HopfAlgebra.Quantum.RootFactorFormal

/-! # Divided-power intertwining in the specialized tensor algebra

The coefficient identity specializes before summation. Consequently
the intertwining relation holds at every order, including orders
at or above the first vanishing quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries Finset
variable {k ι : Type} [Field k] [CharZero k] (D : Datum k ι) (i : ι)

/-- The identity in total degree `l`, without any order assumption on `q`. -/
theorem specialized_intertwining (s : Half) (n l : ℕ) :
    ∑ r ∈ range (min n l + 1), term D i (l-r) * deltaTerm D i s r (n-r) =
      ∑ r ∈ range (min n l + 1), twistTerm D i s r (n-r) * term D i (l-r) :=
  specialize_degree D i s n l (generic_intertwining D i s n l)

/-- A finite root factor intertwines every divided power at its node. -/
theorem partialSum_dp (m : ℕ) (hm : coefficient D i m = 0) (s : Half) (n : ℕ) :
    partialSum D i m * specializedCoproduct D (dp D s i n) =
      twisted D s i n * partialSum D i m :=
  partialSum_of_degrees D i m hm s n (specialized_intertwining D i s n)

end CatLib.QuantumGroup.Lusztig.RootFactor
