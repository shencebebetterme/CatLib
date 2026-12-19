/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:27:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOverlapSpace
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Fixed vectors of the mean of two bounded group operators -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.TwoGenerators
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {G V E : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G → End ℂ V) (mul : ∀ a b v, ρ (a*b) v = ρ a (ρ b v))
    (unit : ∀ v, ρ 1 v = v) (L : V ≃ₗ[ℂ] E)
    (bdd : ∀ v, ∃ C : ℝ, ∀ g, ‖L (ρ g v)‖ ≤ C)
    (p q : G)


include mul unit bdd

/-- An orbit of a nonzero vector stays uniformly away from zero. -/
theorem away [FiniteDimensional ℂ E] {v : V} (ne : v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ g, d ≤ ‖L (ρ g v)‖ := by
  let T (g : G) := (L.toLinearMap.comp ((ρ g).comp L.symm.toLinearMap)).toContinuousLinearMap
  have upper (z : E) : ∃ C : ℝ, ∀ g, ‖T g z‖ ≤ C := bdd (L.symm z)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) upper
  have pos : 0 < C + 1 := by linarith [(norm_nonneg (T 1)).trans (hC 1)]
  refine ⟨‖L v‖ / (C+1),div_pos (norm_pos_iff.mpr (fun h => ne (L.injective (h.trans (map_zero L).symm)))) pos,fun g => ?_⟩
  have inv : T g⁻¹ (L (ρ g v)) = L v := by
    change L (ρ g⁻¹ (L.symm (L (ρ g v)))) = _
    rw [L.symm_apply_apply,← mul,inv_mul_cancel,unit]
  have low := (T g⁻¹).le_of_opNorm_le (show ‖T g⁻¹‖ ≤ C+1 by linarith [hC g⁻¹]) (L (ρ g v))
  rw [inv,mul_comm] at low
  exact (div_le_iff₀ pos).mpr low

/-- A harmonic vector has zero displacement. Otherwise the parallelogram
identity gives a fixed positive increment in squared norm at every step. -/
theorem harmonic [FiniteDimensional ℂ E] (v : V)
    (eq : ρ p v + ρ q v = v + v) : ρ p v = v ∧ ρ q v = v := by
  suffices h : ρ p v = v by rw [h] at eq; exact ⟨h,add_left_cancel eq⟩
  by_contra bad
  obtain ⟨d,hd,low⟩ := away ρ mul unit L bdd (sub_ne_zero.mpr bad)
  obtain ⟨C,hC⟩ := bdd v
  let f (g : G) := ‖L (ρ g v)‖ ^ 2
  have step (g : G) : ∃ a : G, f g + d^2 ≤ f a := by
    have h := parallelogram_law_with_norm ℂ (L (ρ g v)) (L (ρ g (ρ p v - v)))
    have lt := pow_le_pow_left₀ hd.le (low g) 2
    have a : L (ρ g v) + L (ρ g (ρ p v - v)) = L (ρ (g*p) v) := by
      rw [← map_add,← map_add,add_sub_cancel,mul]
    have b : L (ρ g v) - L (ρ g (ρ p v - v)) = L (ρ (g*q) v) := by
      rw [← map_sub,← map_sub,mul]
      exact congrArg L (congrArg (ρ g) (by rw [show v - (ρ p v - v) = v + v - ρ p v by abel,← eq,add_sub_cancel_left]))
    rw [a,b] at h
    rcases le_total (f (g*p)) (f (g*q)) with hl|hl
    · exact ⟨g*q,by unfold f at *; linarith⟩
    exact ⟨g*p,by unfold f at *; linarith⟩
  have reach (m : ℕ) : ∃ g : G, m*d^2 ≤ f g := by
    induction m with
    | zero => exact ⟨1,by simp [f]⟩
    | succ m ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨a,ha⟩ := step g
      exact ⟨a,by push_cast; linarith⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (C^2 / d^2)
  obtain ⟨g,hg⟩ := reach m
  exact ((div_lt_iff₀ (by positivity : 0 < d^2)).mp hm).not_ge
    (hg.trans (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2))

end CatLib.Frobenius.External.Chord.PacketTest.TwoGenerators
