/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:19:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Exact

/-! # A trace bound for the eightfold exceptional coefficient

At ordinary mass four, the trace of a non-extreme pair is at most
one. Indeed the sum of the ordinary squares is 32, so there are only
five possible positive ordinary masses. The integrality equation
discards all nonintegral candidate traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt IsNearIntegralAt.Spectrum
open IsNearIntegralAt.Spectrum.Column InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

set_option maxRecDepth 20000 in
private theorem checked :
    ∀ i : Fin 6, ∀ j : Fin 11,
      let a : ℤ := i.val
      let b : ℤ := j.val
      b ≤ 2*a → traceValue 4 2 a b * (a^2+4*b*(2*a-b)) = 4*(2*a-2*b)^2 →
        a^2 * traceValue 4 2 a b ≤ a^2 +
          15*((if b = 0 then a^2 else 0) + if 2*a-b = 0 then a^2 else 0) := by
  decide +kernel

theorem trace_bound {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (small : a^2 ≤ 32)
    (le : b ≤ 2*a)
    (eq : traceValue 4 2 a b * (a^2+4*b*(2*a-b)) = 4*(2*a-2*b)^2) :
    a^2 * traceValue 4 2 a b ≤ a^2 +
      15*((if b = 0 then a^2 else 0) + if 2*a-b = 0 then a^2 else 0) := by
  have lt : a < 6 := by nlinarith
  have f := checked ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb] at f
  exact f le eq

end CatLib.RankFive.FourInvertibles
