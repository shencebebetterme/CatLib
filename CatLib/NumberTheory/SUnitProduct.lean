/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:31:43 +08:00
-/
module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.DedekindDomain.SInteger

/-! # The finite product formula for S-units

For a number field `K`, retain the infinite places and the prime ideals
in `S`. Each omitted place has absolute value `1` on every `S`-unit. The
product formula therefore becomes a finite product over these places.
Complex places count twice, as in Mathlib's `NumberField.prod_abs_eq_one`.
-/

@[expose] public section
noncomputable section
open IsDedekindDomain NumberField
namespace CatLib.SUnits

variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The infinite places of `K` and the finite places in `S`. -/
abbrev Places := InfinitePlace K ⊕ S

/-- Use `|x|ᵥ^[Kᵥ:ℝ]` at infinity and the normalized nonarchimedean
absolute value `N(𝔭)^(−ord_𝔭(x))` at a prime of `S`. -/
def weight (p : Places K S) (x : K) : ℝ :=
  match p with
  | .inl w => w x ^ w.mult
  | .inr v => (FinitePlace.equivHeightOneSpectrum.symm v.val) x

@[simp] theorem weight_one (p : Places K S) : weight K S p 1 = 1 := by
  cases p <;> simp [weight]

/-- Every local weight is multiplicative, including at zero. -/
theorem weight_mul (p : Places K S) (x y : K) :
    weight K S p (x * y) = weight K S p x * weight K S p y := by
  cases p <;> simp [weight, map_mul, mul_pow]

/-- The weight of any nonzero field element is positive at every place. -/
theorem weight_pos (p : Places K S) {x : K} (h : x ≠ 0) : 0 < weight K S p x := by
  cases p with
  | inl w => exact pow_pos (InfinitePlace.pos_iff.mpr h) _
  | inr v => exact FinitePlace.pos_iff.mpr h

/-- At every finite place outside `S`, an `S`-unit has absolute value `1`. -/
theorem finitePlace_eq_one (x : S.unit K) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (FinitePlace.equivHeightOneSpectrum.symm v) x.val.val = 1 := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    S.unit_valuation_eq_one K x hv]
  simp

variable [Fintype S]

/-- The finite-place factor of the global product reduces to a product over `S`. -/
theorem prod_finitePlace (x : S.unit K) :
    (∏ v : S, (FinitePlace.equivHeightOneSpectrum.symm v.val) x.val.val) =
      ∏ᶠ w : FinitePlace K, w x.val.val := by
  let f (v : HeightOneSpectrum (𝓞 K)) := (FinitePlace.equivHeightOneSpectrum.symm v) x.val.val
  change (∏ v : S, f v.val) = _
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    ← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem]
  change (∏ᶠ v ∈ S, f v) = ∏ᶠ v, f v
  rw [← finprod_mem_univ f]
  apply finprod_mem_inter_mulSupport_eq'
  exact fun v hv => iff_of_true (by_contra fun h => hv (finitePlace_eq_one K S x h)) (Set.mem_univ v)

/-- The normalized weights of an `S`-unit satisfy `∏ᵥ |x|ᵥ = 1` over
the finite set of infinite places and primes in `S`. -/
theorem prod_weight (x : S.unit K) :
    (∏ p : Places K S, weight K S p x.val.val) = 1 := by
  rw [Fintype.prod_sum_type]
  change (∏ w : InfinitePlace K, w x.val.val ^ w.mult) *
    (∏ v : S, (FinitePlace.equivHeightOneSpectrum.symm v.val) x.val.val) = 1
  rw [prod_finitePlace]
  exact NumberField.prod_abs_eq_one x.val.ne_zero

end CatLib.SUnits
