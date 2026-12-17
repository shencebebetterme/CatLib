/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:32:14 +08:00
-/
import CatLib.NumberTheory.SUnitProduct

/-! # Normalized local weights for finite products of units -/

open IsDedekindDomain NumberField CatLib.SUnits
variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

example (w : InfinitePlace K) (x : K) :
    weight K S (.inl w) x = w x ^ w.mult := rfl

example (v : S) (x : K) :
    weight K S (.inr v) x = (FinitePlace.equivHeightOneSpectrum.symm v.val) x := rfl

example (x : S.unit K) (p : Places K S) : 0 < weight K S p x.val.val :=
  weight_pos K S p x.val.ne_zero

/-- Ratios of two `S`-units also have product one over the same places. -/
example [Fintype S] (x y : S.unit K) :
    (∏ p : Places K S, weight K S p (x.val.val / y.val.val)) = 1 := by
  rw [← Units.val_div_eq_div_val]
  exact prod_weight K S (x / y)

#print axioms weight_one
#print axioms weight_mul
#print axioms weight_pos
#print axioms finitePlace_eq_one
#print axioms prod_finitePlace
#print axioms prod_weight
