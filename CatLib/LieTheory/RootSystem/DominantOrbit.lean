/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:58:20 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import CatLib.LieTheory.RootSystem.ChamberOrbit
public import Mathlib.GroupTheory.Coxeter.Length

/-! # Integral Weyl orbits and alternants -/

@[expose] public section

namespace CatLib.LieTheory

open RootPairing
variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsRootSystem]
omit [Fintype ι] [P.IsRootSystem] in
/-- The Weyl group preserves integrality on every coroot. -/
theorem weyl_mem_integralWeights (w : P.weylGroup) {x : M} (hx : x ∈ integralWeights P) :
    w • x ∈ integralWeights P := by
  apply (Submodule.mem_iInf _).mpr
  intro i
  obtain ⟨j, rfl⟩ := w.val.indexEquiv.surjective i
  have hz := (Submodule.mem_iInf _).mp hx j
  change ∃ n : ℤ, (n : ℝ) = P.coroot' _ (w.val.weightEquiv x)
  rw [w.val.coroot'_weightEquiv]
  exact hz
/-- Every integral orbit meets the closed dominant chamber. -/
theorem exists_dominantIntegral_in_orbit [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {x : M} (hx : x ∈ integralWeights P) : ∃ w : P.weylGroup, IsDominantIntegralWeight P b (w • x) := by
  obtain ⟨w, hw⟩ := exists_weylGroup_weak_sign P x (weylVector P b)
  refine ⟨w, fun i hi ↦ ?_⟩
  have hpos : 0 ≤ P.coroot' i (w • x) := by simpa [coroot_weylVector P b hi] using hw i
  obtain ⟨z, hz⟩ := (Submodule.mem_iInf _).mp (weyl_mem_integralWeights P w hx) i
  change (z : ℝ) = P.coroot' i (w • x) at hz
  have hnat : 0 ≤ z := by exact_mod_cast (hz ▸ hpos : (0 : ℝ) ≤ (z : ℝ))
  exact ⟨z.toNat, by rw [← hz]; exact_mod_cast (Int.toNat_of_nonneg hnat).symm⟩

section Alternant
variable {W B μ : Type*} [Group W] [Fintype W] [AddCommGroup μ] [MulAction W μ]
    {m : CoxeterMatrix B} (cs : CoxeterSystem m W)
omit [Fintype W] in
/-- Length parity defines a multiplicative sign. -/
theorem coxeter_sign_mul (u v : W) :
    (-1 : ℤ) ^ cs.length (u * v) = (-1) ^ cs.length u * (-1) ^ cs.length v := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, cs.length_mul_mod_two, ← neg_one_pow_eq_pow_mod_two]
/-- Translation permutes the signed orbit sum with its Coxeter sign. -/
theorem weylAlternant_skew (u : W) (x : μ) :
    AddMonoidAlgebra.mapDomainAddEquiv ℤ (MulAction.toPerm u) (weylAlternant cs.length x) =
      ((-1 : ℤ) ^ cs.length u) • weylAlternant cs.length x := by
  have h (v : W) : ((-1 : ℤ) ^ cs.length u) * (-1) ^ cs.length (u * v) = (-1) ^ cs.length v := by
    rw [coxeter_sign_mul cs, ← mul_assoc, ← mul_pow]
    simp
  simp only [weylAlternant, map_sum, AddMonoidAlgebra.mapDomainAddEquiv_single, Finset.smul_sum]
  calc
    _ = ∑ v : W, (-1 : ℤ) ^ cs.length u • AddMonoidAlgebra.single (((u * v) • x)) ((-1) ^ cs.length (u * v)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [AddMonoidAlgebra.smul_single]
      change AddMonoidAlgebra.single (u • (v • x)) _ = AddMonoidAlgebra.single ((u * v) • x) (((-1 : ℤ) ^ cs.length u) * (-1) ^ cs.length (u * v))
      rw [h, mul_smul]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft u) (fun v : W ↦ (-1 : ℤ) ^ cs.length u • AddMonoidAlgebra.single (v • x) ((-1 : ℤ) ^ cs.length v))
end Alternant
end CatLib.LieTheory
