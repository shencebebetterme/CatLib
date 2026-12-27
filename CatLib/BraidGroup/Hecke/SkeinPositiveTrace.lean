/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Homfly/SkeinLimit, Homfly/MarkovTrace/Proofs.
-/
module

public import CatLib.BraidGroup.Hecke.SkeinTower
public import CatLib.BraidGroup.Hecke.PositiveMarkovLimit
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Positive Markov traces on the HOMFLY braid skein limit

We use the same involution as in the Hecke tower. The standard Hecke equivalence
intertwines the tower maps, so its direct limit transports positivity with no
additional compatibility conditions.
-/

namespace CatLib.Homfly

/-- The power series with coefficients `k !` has radius of convergence zero. -/
theorem radius_ofScalars_factorial :
    (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ => ((k.factorial : ℕ) : ℂ))).radius = 0 := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto
  have h : (fun n : ℕ => ‖((n.succ.factorial : ℕ) : ℂ)‖ / ‖((n.factorial : ℕ) : ℂ)‖) =
      fun n : ℕ => ((n : ℝ) + 1) := by
    funext n
    rw [Complex.norm_natCast, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul,
      mul_div_assoc, div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_one]
    push_cast
    ring
  rw [h]
  exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop


/-- The factorial dimensions of the stages give radius zero. -/
theorem radius_ofScalars_skein_finrank (t x : ℂ) (ht : t ≠ 0) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun k : ℕ => (Module.finrank ℂ (SkeinAlgebra ℂ t x k) : ℂ))).radius = 0 := by
  simp only [SkeinAlgebra.finrank_eq_factorial t x ht]
  exact radius_ofScalars_factorial

namespace SkeinAlgebra

open CatLib.HeckeAlgebra

variable (t : ℂˣ) (x q : ℝ) (hq : 0 < q) (hqx : Real.sqrt q - (Real.sqrt q)⁻¹ = x)

/-- The standard Hecke comparison at the positive square root of a real parameter. -/
noncomputable def realLimitEquiv (hq : 0 < q) (hqx : Real.sqrt q - (Real.sqrt q)⁻¹ = x) :
    SkeinLimit ℂ t x ≃ₐ[ℂ] HeckeAlgebra.Limit ℂ ((q : ℂ) - 1) (q : ℂ) :=
  stdLimitEquiv t (Units.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
    x q (by simp only [Units.val_mk0, ← Complex.ofReal_inv, ← Complex.ofReal_sub, hqx])
    (by simp only [Units.val_mk0, ← Complex.ofReal_mul, Real.mul_self_sqrt hq.le])

/-- Every Hecke Markov parameter in the interval gives a positive definite trace
on the direct limit of the braid skein quotients. -/
theorem exists_positive_markovTrace (hx : x ≠ 0) (η : ℝ)
    (hη : η ∈ Set.uIcc (1 / (1 + q)) (q / (1 + q))) :
    let Φ := realLimitEquiv t x q hq hqx
    let σ := limitStarAnti q (one_add_real_ne_zero hq.le) (Or.inl (Complex.conj_ofReal q))
    ∃ T : SkeinLimit ℂ t x →ₗ[ℂ] ℂ,
      IsMarkovTrace (q : ℂ) (T ∘ₗ Φ.symm.toLinearMap) ∧
      T (Φ.symm (toLimit ((q : ℂ) - 1) (q : ℂ) 2 (idem (q : ℂ) 0))) = (η : ℂ) ∧
      ∀ a, a ≠ 0 → 0 < (T (Φ.symm (σ (Φ a)) * a)).re ∧ (T (Φ.symm (σ (Φ a)) * a)).im = 0 := by
  have hq1 : q ≠ 1 := by
    rintro rfl
    apply hx
    rw [← hqx, Real.sqrt_one, inv_one, sub_self]
  intro Φ σ
  obtain ⟨Tr, hTr, hpos⟩ := exists_positive_markovTrace_limit q hq hq1 η hη
  refine ⟨Tr ∘ₗ Φ.toLinearMap, ?_, ?_, fun a ha => ?_⟩
  · have h : (Tr ∘ₗ Φ.toLinearMap) ∘ₗ Φ.symm.toLinearMap = Tr :=
      LinearMap.ext fun y => congrArg Tr (Φ.apply_symm_apply y)
    rw [h]
    exact hTr.1
  · change Tr (Φ (Φ.symm _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact hTr.2
  · have hp := hpos (Φ a) fun h => ha (Φ.injective (h.trans (map_zero Φ).symm))
    have e : (Tr ∘ₗ Φ.toLinearMap) (Φ.symm (σ (Φ a)) * a) = Tr (σ (Φ a) * Φ a) := by
      change Tr (Φ (Φ.symm (σ (Φ a)) * a)) = _
      rw [map_mul, AlgEquiv.apply_symm_apply]
    rw [e]
    exact hp

end SkeinAlgebra

end CatLib.Homfly
