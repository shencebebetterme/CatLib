/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:33:13 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularPower
public import CatLib.FusionCategory.Indicators.GaloisTrace
public import CatLib.FusionCategory.Indicators.RotationTraceBound

/-! # Prime-order regular indicators

The regular indicator is a dimension-weighted sum of traces, with no
integrality assumption on the dimension character. See Bruillard, Ng,
Rowell and Wang, *Rank-finiteness for modular categories*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (hs : p.IsSpherical)

/-- Weighted indicator of order `n+1`. The rotation convention uses
`Hom(𝟙,(Xᵢᘁ)^(n+1))` for the simple labelled `i`. -/
def regularIndicator (n : ℕ) : ℂ :=
  ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep *
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (i.repᘁ : C) n)

include hs in
/-- Reduction of the regular indicator of prime order `q` satisfies
`φ(ν_q)^q = φ(dim(C))^(q-1)` in a braided spherical fusion category. -/
theorem regularIndicator_reduction [BraidedCategory C] {n : ℕ} (hq : (n+1).Prime)
    {K : Type*} [CommRing K] [IsDomain K] [CharP K (n+1)] (f : integralClosure ℤ ℂ →+* K) :
    ∃ z : integralClosure ℤ ℂ, (z : ℂ) = regularIndicator p n ∧
      f z ^ (n+1) = f (sphericalDimensionInteger p) ^ n := by
  let : Fact (n+1).Prime := ⟨hq⟩
  choose a tr red using fun i : SimpleClass C =>
    prime_order_trace_reduction hq (cyclicRotationLinear ℂ p (i.repᘁ : C) n)
      (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ n) f
  refine ⟨∑ i, simpleDimensionInteger p i * a i, ?_, ?_⟩
  · simp [regularIndicator, simpleDimensionInteger, tr]
  · rw [map_sum, sum_pow_char]
    have hnat (l : ℕ) : (l : K)^(n+1) = (l : K) := map_natCast (frobenius K (n+1)) l
    simp only [map_mul, mul_pow, red, hnat]
    simpa only [Nat.add_sub_cancel] using regular_power_vacuum p hs f hq

end CatLib
