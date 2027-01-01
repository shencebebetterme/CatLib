/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:39:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.NormalizedCuts

/-! # Local coefficient rings at positive depth
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing Polynomial
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem series_local_ring : IsLocalRing (seriesOrder ℓ) :=
  inferInstanceAs (IsLocalRing (seriesValuation ℓ))

theorem cut_nontrivial (n : ℕ) : Nontrivial (seriesCut ℓ (n+1)) := by
  have := series_local_ring ℓ
  have := series_local ℓ
  apply Ideal.Quotient.nontrivial_iff.mpr
  apply ne_of_lt
  apply lt_of_le_of_lt _ (maximalIdeal.isMaximal (seriesOrder ℓ)).lt_top
  exact (Ideal.map_mono (Ideal.pow_le_self (Nat.succ_ne_zero n))).trans (map_maximalIdeal_le _)

theorem cut_local_ring (n : ℕ) : IsLocalRing (seriesCut ℓ (n+1)) := by
  have := cut_nontrivial ℓ n
  have := series_local_ring ℓ
  infer_instance

theorem cut_characteristic (n : ℕ) : CharP (seriesCut ℓ (n+1)) ℓ := by
  have := cut_nontrivial ℓ n
  exact CharP.of_ringHom_of_ne_zero (((seriesReduce ℓ (n+1)).comp
    (algebraMap (Series ℓ) (seriesOrder ℓ))).comp
      (PowerSeries.C : ZMod ℓ →+* Series ℓ)) ℓ (Fact.out : ℓ.Prime).ne_zero

theorem series_integral {x : SeriesClosure ℓ} (h : IsIntegral (seriesOrder ℓ) x) :
    x ∈ seriesOrder ℓ := by
  have : IsFractionRing (seriesOrder ℓ) (SeriesClosure ℓ) :=
    inferInstanceAs (IsFractionRing (seriesValuation ℓ) (SeriesClosure ℓ))
  have : IsIntegrallyClosed (seriesOrder ℓ) :=
    inferInstanceAs (IsIntegrallyClosed (seriesValuation ℓ))
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact z.property

theorem series_root {P : Polynomial (seriesOrder ℓ)} (m : P.Monic) {x : SeriesClosure ℓ}
    (h : IsRoot (P.map (seriesOrder ℓ).val.toRingHom) x) : x ∈ seriesOrder ℓ := by
  apply series_integral
  refine ⟨P,m,?_⟩
  rw [IsRoot.def,eval_map] at h
  exact h

end CatLib.Frobenius.Deformation
