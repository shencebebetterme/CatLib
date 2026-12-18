/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:28:05 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.PairCost
public import CatLib.NumberTheory.SmallHouse.PolygonPeaks

/-! # Exclusion of two frequency pairs with an optional constant -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
open Harmonic
variable {p N : ℕ} {a b c u v : ℂ}

theorem signed_unit (r : conj a = a) (ua : IsOfFinOrder a) : a = 1 ∨ a = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((square_fixed r (unit_norm ua)).trans (one_pow 2).symm)

theorem Sample.cost_sign (A : Sample N) (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N)
    (za : a ≠ 0) (zb : b ≠ 0) (rc : conj c = c) (zc : c ≠ 0)
    (h : A.cost a b c < 115/3) : a = b ∧ (a = 1 ∨ a = -1) := by
  have flip := (A.cost_comm ma mb (c := c)).trans_lt h
  have ua := A.cost_unit ma mb mc za zb h
  have ub := A.cost_unit mb ma mc zb za flip
  have ra := A.cost_real ma mb mc rc ua ub zc h
  have rb := A.cost_real mb ma mc rc ub ua zc flip
  refine ⟨?_,signed_unit ra ua⟩
  by_contra ne
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp ((square_fixed ra (unit_norm ua)).trans
    (square_fixed rb (unit_norm ub)).symm)).resolve_left ne
  have four : A.mass (a-b) = 4 := by
    apply A.mass_value
    intro σ
    rw [neg,show -b-b = -(2*b) by ring,map_neg,map_mul,map_ofNat,norm_neg,norm_mul,
      torsion_norm ub σ]
    norm_num
  unfold Sample.cost at h
  rw [ra,rb,sub_self,sub_self,A.mass_zero,A.mass_torsion ua,A.mass_torsion ub,four] at h
  linarith [A.one_le_mass mc zc,A.mass_nonneg (a-c),A.mass_nonneg (b-c)]

theorem Sample.two_pairs (A : Sample N) (hp : p = 11 ∨ p = 13) (modes : Modes p u v)
    (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N) (za : a ≠ 0) (zb : b ≠ 0)
    (rc : conj c = c) (h : A.cost a b c < 115/3)
    (bound : ∀ σ : Aut, ∀ k < p, k ≠ 0 →
      |tone (σ u) (σ a) k + tone (σ v) (σ b) k + (σ c).re| ≤ 76/33) : False := by
  have signs : a = b ∧ (a = 1 ∨ a = -1) := by
    by_cases zc : c = 0
    · refine modes.real_pairs A.pos ma mb (A.cost_unit ma mb mc za zb h)
        (A.cost_unit mb ma mc zb za ((A.cost_comm ma mb).trans_lt h)) ?_
      simpa [zc] using bound
    exact A.cost_sign ma mb mc za zb rc zc h
  have test (σ : Aut) : (σ c).re ≠ 0 ∧ |(σ c).re| < 1 := by
    have t {d : ℝ} := constant_bound (d := d) hp (modes.map σ).left (modes.map σ).right
    have y := bound σ
    rw [← signs.1] at y
    rcases signs.2 with e|e
    · exact t (d := (σ c).re) (by simpa [e] using y)
    have neg := t (d := -(σ c).re) fun k hk ok => by
      rw [← abs_neg]
      have l := y k hk ok
      simp only [e,map_neg,map_one,tone,mul_neg,mul_one,Complex.neg_re] at l ⊢
      convert l using 2
      ring
    simpa using neg
  have nz : c ≠ 0 := fun e => (test (AlgEquiv.refl)).1 (by rw [e,map_zero,Complex.zero_re])
  obtain ⟨σ,l⟩ := large_embedding A.pos mc nz
  have real := (conj_comm A.pos mc σ).trans (congrArg σ rc)
  rw [← Complex.conj_eq_iff_re.mp real,Complex.norm_real,Real.norm_eq_abs] at l
  exact (test σ).2.not_ge l

end CatLib.CyclotomicMean
