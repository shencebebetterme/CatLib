/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:32:26 +08:00
-/
module

public import CatLib.Modular.HigherGaussGalois
public import CatLib.Modular.CentralCharge

/-! # Higher Gauss sums at arbitrary integer indices

Ng–Schopieray–Wang, Theorem 4.1. Both the index and the multiplier
may be negative. The action of the field automorphism is only prescribed
on the twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical ComplexConjugate
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ


theorem integerGaussSum_neg (n : ℤ) :
    integerGaussSum r (-n) = conj (integerGaussSum r n) := by
  unfold integerGaussSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,ribbonSimpleDimension_real,map_zpow₀,
    ← Complex.inv_eq_conj (ribbonTwist_norm_one r i),inv_zpow,zpow_neg]

/-- One inverse power automorphism works on every root of the given
order, including when the exponent is negative. -/
theorem inverse_power_automorphism {N : ℕ} (pos : 0 < N) (n : ℤ)
    (cop : n.natAbs.Coprime N) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : ℂ, z ^ N = 1 → σ z ^ n = z := by
  obtain ⟨τ,hτ⟩ := CyclotomicProjection.power_automorphism pos cop.symm
  have h (z : ℂ) (hz : z ^ N = 1) : τ.symm z ^ n.natAbs = z := by
    rw [← hτ _ (by rw [← map_pow,hz,map_one])]
    exact τ.apply_symm_apply _
  rcases Int.natAbs_eq n with e|e
  · exact ⟨τ.symm.toRingEquiv,fun z hz => by rw [e,zpow_natCast]; exact h z hz⟩
  refine ⟨τ.symm.toRingEquiv.trans starRingAut, fun z hz => ?_⟩
  change conj (τ.symm z) ^ n = z
  rw [e,zpow_neg,zpow_natCast,← map_pow,h z hz,
    ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz pos.ne'),inv_inv]

include hm in
theorem integerGaussSum_ne_zero (n : ℤ) (cop : n.natAbs.Coprime (ribbonTwistLevel r)) :
    integerGaussSum r n ≠ 0 := by
  have h := higherGaussSum_ne_zero_of_coprime r hm n.natAbs cop
  rcases Int.natAbs_eq n with e|e
  · rw [e,integerGaussSum_natCast]; exact h
  rw [e,integerGaussSum_neg,integerGaussSum_natCast]
  exact (map_ne_zero _).mpr h

/-- The phase of the signed higher Gauss sum. -/
def higherCentralCharge (n : ℤ) : ℂ :=
  integerGaussSum r n / (‖integerGaussSum r n‖ : ℂ)

end CatLib.FusionCenter
