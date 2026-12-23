/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:02:08 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.Inflation

/-! # The cyclic inflation multiplier and vanishing criterion -/

public section
namespace CatLib.GroupIndicator.Cyclic
open CategoryTheory MonoidalCategory TwistedGradedVec GroupTheoreticalCategory Inflation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    {N : ℕ} [NeZero N] (p : G →* C N) (ker : P.H ≤ p.ker) (t : ℤ)

local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "w" => Inflation.cocycle h p (twist_cocycle t)
local notation "d" => Inflation.agree h P p (normalized (root N ^ (-t))) ker
local notation "Q" => Agree.datum P (w) (d)
local notation "E" => Agree.equivalence P (w) (d)
local notation "D'" => GroupTheoreticalCategory (w) P.H P.ψ (SubgroupDatum.law (Q))

include n in
/-- Proposition 5.2 with the exponential multiplier of (5.8). -/
theorem cyclic_inflation :
    ∃ (q : PivotalStructure (D)) (r : PivotalStructure (D')), q.IsSpherical ∧ r.IsSpherical ∧
    ∀ (M : D) [Simple M] (g : G), HasDegree M g → ∀ i : ℕ,
      (∀ s : ℕ, i+1 = s * orderOf (p g) →
        value (w) (Q) r ((E).functor.obj M) i =
          (↑((root N ^ N) ^ (-(s*t*exponent (p g))) : ℂˣ) : ℂ) * value h P q M i) ∧
      (¬ orderOf (p g) ∣ i+1 →
        value h P q M i = 0 ∧ value (w) (Q) r ((E).functor.obj M) i = 0) := by
  obtain ⟨q,r,hq,hr,a⟩ := comparison h n P p (twist_cocycle t) (normalized _) ker
  refine ⟨q,r,hq,hr,fun M _ g hg i => ?_⟩
  obtain ⟨_,e,z⟩ := a M g hg i
  rw [e]
  constructor
  · intro s hs
    rw [hs, Nat.cast_mul, ← Units.val_inv_eq_inv_val, twist_factor]
  · intro m
    exact ⟨z m, by rw [z m, mul_zero]⟩

end CatLib.GroupIndicator.Cyclic
