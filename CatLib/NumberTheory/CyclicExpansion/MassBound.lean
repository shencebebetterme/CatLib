/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.RankGap
public import CatLib.LinearAlgebra.BandedFamily.Density

/-! # Bounds for cyclic trace mass from generic rank density
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open BandedFamily Module Filter
universe u

variable {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Dimension, linear independence and volume hypotheses at a single level.
The comparison dimension `D` need not be an integer. -/
structure IsLatticeLevel {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : (ι → ℤ) → κ → W) (R : Finset (ι → ℤ)) (r B M : ℕ) (D n c ε : ℝ) : Prop where
  volume : c * (r : ℝ) ^ Fintype.card ι ≤ D
  dimension : (finrank ℂ W : ℝ) ≤ n * D + ε * (r : ℝ) ^ Fintype.card ι
  bound : ∀ σ ∈ R, ∀ i, |σ i| ≤ B * r
  independent : LinearIndependent ℂ (fun x : R × κ => e x.1 x.2)
  interior : (1 - ε) * D ≤ Nat.card {σ : R // (σ : ι → ℤ) ∈ boxInterior R M}

/-- The absolute coefficient sum and the generic rank density of the
support polynomial cannot together exceed the normalized dimension at
arbitrarily large periodic levels. The error tolerance and interior width
are uniform in both the root of unity and the space. -/
theorem eventually_infinite_of_rank_density (h : IsCyclicExpansion t P)
    {n d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : n < (∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)|) + d) (k : ℤ) (B : ℕ)
    (Q : ℕ → BandedFamily ι κ) (m : ℕ → ℕ)
    (hQ : ∀ N > 0, (Q N).HasRankDensity d) :
    ∃ ε > 0, ∃ N > 0, ∃ M, ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (U : Module.End ℂ W) (D : ℝ) (e : (ι → ℤ) → κ → W) (R : Finset (ι → ℤ)),
        IsScaledTrace t k r A U D → IsLatticeLevel e R r B M D n c ε →
        (∀ σ ∈ boxInterior R (m N), (Q N).ActsAt e
          (Polynomial.aeval U (supportPolynomial P A k N)) A σ) → ¬ IsOfFinOrder U := by
  set s := ∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)|
  set ε := min (min c d) ((s + d - n) / (2 * (d + 2 + 2 / c)))
  have hs' : 0 < s + d - n := sub_pos.mpr hs
  have hε : 0 < ε := by positivity
  have hεc : ε ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hεn : ε * (2 * (d + 2 + 2 / c)) ≤ s + d - n :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,hN,r₀,hmass⟩ := exists_finrank_ker_aeval.{u} h hε (n+1) k
  obtain ⟨M,hrank⟩ := (hQ N hN).eventually_le_finrank_range.{u} hd hε B (m N)
  refine ⟨ε,hε,N,hN,M,?_⟩
  filter_upwards [eventually_ge_atTop r₀, eventually_gt_atTop 0, hrank] with r hr hr0 hg
  intro A ha W _ _ _ U D e R ht hl hact hU
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl.volume
  have hv : ε * (r : ℝ) ^ Fintype.card ι ≤ ε / c * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hl.volume hε.le
  have hu : (finrank ℂ W : ℝ) ≤ (n + 1) * D := by
    have hp := mul_le_mul_of_nonneg_right ((div_le_one hc).2 hεc) hD.le
    linarith [hl.dimension]
  let f := Polynomial.aeval U (supportPolynomial P A k N)
  have hker : (s - ε) * D ≤ finrank ℂ (LinearMap.ker f) :=
    hmass r hr A ha U D hD hu hU ht
  have hrange := hg A (IsPrimitiveRoot.coe_units_iff.mpr ha) W e f R hl.bound hl.independent hact
  have hrn : (finrank ℂ (LinearMap.range f) : ℝ) +
      finrank ℂ (LinearMap.ker f) = finrank ℂ W := by
    exact_mod_cast f.finrank_range_add_finrank_ker
  have hi := mul_le_mul_of_nonneg_left hl.interior (sub_nonneg.mpr hεd)
  have he : s - ε + (d - ε) * (1 - ε) ≤ n + 2 * (ε / c) := by
    refine le_of_mul_le_mul_right ?_ hD
    linarith only [hker,hrange,hrn,hi,hv,hl.dimension]
  have hdiv : 2 * (ε / c) = ε * (2 / c) := by ring
  nlinarith only [hs',hεn,he,hdiv,sq_nonneg ε]

/-- A sharp mass bound when periodic operators occur at arbitrarily high
levels. For density `n - 1`, this gives absolute coefficient sum at most one. -/
theorem sum_abs_coeff_add_density_le (h : IsCyclicExpansion t P)
    {n d c : ℝ} (hd : 0 < d) (hc : 0 < c) (k : ℤ) (B : ℕ)
    (Q : ℕ → BandedFamily ι κ) (m : ℕ → ℕ)
    (hQ : ∀ N > 0, (Q N).HasRankDensity d)
    (hlevel : ∀ ε > 0, ∀ N > 0, ∀ M, ∃ᶠ r : ℕ in atTop,
      ∃ A : ℂˣ, IsPrimitiveRoot A (4*r) ∧
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (U : Module.End ℂ W) (D : ℝ) (e : (ι → ℤ) → κ → W) (R : Finset (ι → ℤ)),
        IsOfFinOrder U ∧ IsScaledTrace t k r A U D ∧ IsLatticeLevel e R r B M D n c ε ∧
        ∀ σ ∈ boxInterior R (m N), (Q N).ActsAt e
          (Polynomial.aeval U (supportPolynomial P A k N)) A σ) :
    (∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)|) + d ≤ n := by
  by_contra! hs
  obtain ⟨ε,hε,N,hN,M,he⟩ :=
    eventually_infinite_of_rank_density.{u} h hd hc hs k B Q m hQ
  refine hlevel ε hε N hN M (he.mono ?_)
  rintro r hr ⟨A,ha,W,_,_,_,U,D,e,R,hU,ht,hl,hact⟩
  exact hr A ha U D e R ht hl hact hU

end CatLib.CyclicExpansion
