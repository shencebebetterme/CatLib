/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:37:35 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherIndicator
public import Mathlib.Analysis.Complex.Basic

/-! # Size of conjugates of cyclic rotation traces -/

@[expose] public section
noncomputable section
namespace CatLib

/-- Every conjugate of the trace of a positive finite-order endomorphism
has modulus at most the dimension of its representation space. -/
theorem finiteOrderTrace_norm_le_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) {n : ℕ} (hn : 0<n) (per : T^n=1)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : ‖σ (LinearMap.trace ℂ V T)‖≤Module.finrank ℂ V := by
  classical
  have bound (s : Multiset ℂ) (h : ∀ z∈s, z^n=1) : ‖σ s.sum‖≤(s.card:ℝ) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have root : (σ a)^n=1 := by rw [←map_pow,h a (by simp),map_one]
      have norm := Complex.norm_eq_one_of_pow_eq_one root hn.ne'
      have tail := ih (fun z mem => h z (Multiset.mem_cons_of_mem mem))
      rw [Multiset.sum_cons,map_add,Multiset.card_cons,Nat.cast_add_one]
      linarith only [norm_add_le (σ a) (σ s.sum),tail,norm]
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have card : T.charpoly.roots.card=Module.finrank ℂ V := by
    rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _) |>.symm,LinearMap.charpoly_natDegree]
  rw [←card]
  apply bound
  intro z hz
  have root := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hz
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr root).exists_hasEigenvector
  apply smul_left_injective ℂ hv.2
  simpa only [per,Module.End.one_apply,one_smul] using (hv.pow_apply n).symm

end CatLib
