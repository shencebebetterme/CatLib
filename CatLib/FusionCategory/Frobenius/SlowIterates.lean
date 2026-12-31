/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:52:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusGrowth
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Moderate growth of matrix coefficients of powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open Filter ValuedDescent IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Module

abbrev sequences : Subring (ℕ → ℂ) := ring.toSubring.comap (quotient U)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : End ℂ V}

theorem term_mem (z c : ℂ) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    (fun n => (n.choose j : ℂ) * z^(n-j) * c) ∈ sequences := by
  refine sequences.mul_mem (sequences.mul_mem ?_ ?_) (show Slow (base U c) from constant c)
  · refine ⟨_,j,rfl,Eventually.of_forall fun n => ?_⟩
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.choose_le_pow n j
  · refine ⟨_,0,rfl,Eventually.of_forall fun n => ?_⟩
    rw [pow_zero,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz

theorem expand (z : ℂ) (v : V) (l : V →ₗ[ℂ] ℂ)
    {d n : ℕ} (hd : ((T-z • 1)^d) v = 0) (hn : d ≤ n) :
    l ((T^n) v) =
      ∑ j ∈ Finset.range d, (n.choose j : ℂ) * z^(n-j) * l (((T-z • 1)^j) v) := by
  let D := T-z • 1
  have eq : T ^ n = (D + z • 1)^n := by rw [show D + z • 1 = T by exact sub_add_cancel ..]
  have comm : Commute D (z • 1) := (Commute.one_right D).smul_right z
  conv_lhs => rw [eq,comm.add_pow,LinearMap.sum_apply,map_sum]
  refine (Finset.sum_subset (Finset.range_mono (hn.trans (Nat.le_succ n))) ?_).symm.trans ?_
  · intro j _ notin
    have hj : d ≤ j := Nat.le_of_not_gt (mt Finset.mem_range.mpr notin)
    have e : (D^j) v = 0 := by
      rw [← Nat.sub_add_cancel hj,pow_add,Module.End.mul_apply,show (D ^ d) v = 0 from hd,map_zero]
    simp only [← nsmul_eq_mul',LinearMap.smul_apply,Module.End.mul_apply,smul_pow,one_pow,
      Module.End.one_apply,map_smul,e,smul_zero,map_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← nsmul_eq_mul',LinearMap.smul_apply,Module.End.mul_apply,smul_pow,one_pow,
      Module.End.one_apply,map_smul]
    rw [map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem slow_iterates [FiniteDimensional ℂ V] (h : ∀ z, T.HasEigenvalue z → ‖z‖ ≤ 1)
    (v : V) (l : V →ₗ[ℂ] ℂ) : (fun n : ℕ => l ((T^n) v)) ∈ sequences := by
  have top : v ∈ ⨆ z, T.maxGenEigenspace z := by rw [T.iSup_maxGenEigenspace_eq_top]; trivial
  have zero : (fun n : ℕ => l ((T^n) 0)) ∈ sequences := by
    simp only [map_zero]
    exact sequences.zero_mem
  refine Submodule.iSup_induction (motive := fun x => (fun n : ℕ => l ((T^n) x)) ∈ sequences) _ top ?_ zero ?_
  · intro z v hv
    by_cases bot : v = 0
    · rwa [bot]
    obtain ⟨d,hd⟩ := (T.mem_maxGenEigenspace _ _).mp hv
    have hz : ‖z‖ ≤ 1 := h z (End.hasEigenvalue_of_hasGenEigenvalue (k := d) fun e =>
      bot (show v ∈ (⊥ : Submodule ℂ V) from e ▸ (End.mem_genEigenspace_nat.mpr hd)))
    let f : ℕ → ℕ → ℂ := fun j n => (n.choose j : ℂ) * z^(n-j) * l (((T-z • 1)^j) v)
    have e : quotient U (fun n : ℕ => l ((T^n) v)) = quotient U (∑ j ∈ Finset.range d, f j) := by
      apply (quotient_eq _).mpr
      filter_upwards [(eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)] with n hn
      rw [Finset.sum_apply]
      exact expand z v l hd hn
    change quotient U _ ∈ ring
    rw [e]
    exact sequences.sum_mem fun j _ => term_mem z _ hz j
  · intro v w hv hw
    simp only [map_add]
    exact sequences.add_mem hv hw

end CatLib.Frobenius.Growth
