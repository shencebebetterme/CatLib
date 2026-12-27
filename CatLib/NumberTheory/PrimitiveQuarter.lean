/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.IntervalCases

/-! # Primitive roots of every large order near the imaginary unit
-/

@[expose] public section
noncomputable section
open Filter Topology

/-- For every positive denominator there is a reduced fraction within
`2 / p` of one quarter. -/
theorem Nat.exists_coprime_near_quarter (p : ℕ) (hp : 0 < p) :
    ∃ k : ℕ, k.Coprime p ∧ 4 * k ≤ p + 8 ∧ p ≤ 4 * k + 8 := by
  have aux (k : ℕ) (h : Odd k)
      (hd : p + 2 = 4*k ∨ p = 4*k + 2 ∨ p + 4 = 4*k ∨ p + 8 = 4*k) :
      k.Coprime p := by
    apply Nat.coprime_of_dvd'
    intro d _ hu hv
    have hd8 : d ∣ 8 := by
      have hw := hu.mul_left 4
      rcases hd with e|e|e|e
      · rw [← e] at hw
        exact (Nat.dvd_add_right hv |>.mp hw).trans (by decide)
      · rw [e] at hv
        exact (Nat.dvd_add_right hw |>.mp hv).trans (by decide)
      · rw [← e] at hw
        exact (Nat.dvd_add_right hv |>.mp hw).trans (by decide)
      · rw [← e] at hw
        exact (Nat.dvd_add_right hv |>.mp hw)
    simp [Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr h).pow_right 3) hu hd8]
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ p = 4 * m + r :=
    ⟨p/4,p%4,Nat.mod_lt _ (by decide),(Nat.div_add_mod p 4).symm⟩
  interval_cases r
  · rcases Nat.even_or_odd m with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨2*j+1,aux _ ⟨j,rfl⟩ (by omega),by omega,by omega⟩
    · exact ⟨2*j+3,aux _ ⟨j+1,by omega⟩ (by omega),by omega,by omega⟩
  · exact ⟨m,by simp,
      by omega,by omega⟩
  · rcases Nat.even_or_odd m with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨2*j+1,aux _ ⟨j,rfl⟩ (by omega),by omega,by omega⟩
    · exact ⟨2*j+1,aux _ ⟨j,rfl⟩ (by omega),by omega,by omega⟩
  · refine ⟨m+1,?_,by omega,by omega⟩
    apply Nat.coprime_of_dvd'
    intro d _ hd he
    have h := hd.mul_left 4
    rw [show 4 * (m+1) = 4*m+3+1 by omega] at h
    exact (Nat.dvd_add_right he).mp h

/-- The distance between two points of the unit circle is at most the difference of their
arguments. -/
theorem Complex.norm_exp_mul_I_sub_exp_mul_I_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le


/-- A primitive pth root approximating the positive imaginary unit. -/
theorem Complex.exists_isPrimitiveRoot_near_I (p : ℕ) (hp : 0 < p) :
    ∃ z : ℂ, IsPrimitiveRoot z p ∧ ‖z - Complex.I‖ ≤ 4 * Real.pi / p := by
  obtain ⟨k,hk,h1,h2⟩ := Nat.exists_coprime_near_quarter p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hprim := Complex.isPrimitiveRoot_exp_of_coprime k p hp.ne' hk
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (k / (p : ℕ))) =
      Complex.exp ((2 * Real.pi * k / p : ℝ) * Complex.I) := by
    congr 1
    push_cast
    field_simp
  rw [hexp] at hprim
  refine ⟨_,hprim,?_⟩
  have e : Complex.exp ((Real.pi/2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hpi := Real.pi_pos
  refine (show ‖_ - Complex.I‖ ≤ |2 * Real.pi * k / p - Real.pi / 2| by
    simpa only [e] using Complex.norm_exp_mul_I_sub_exp_mul_I_le (2 * Real.pi * k / p)
      (Real.pi / 2)).trans ?_
  have h1' : (4 * k : ℝ) ≤ p + 8 := by exact_mod_cast h1
  have h2' : (p : ℝ) ≤ 4 * k + 8 := by exact_mod_cast h2
  have heq : 2 * Real.pi * k / p - Real.pi / 2 = Real.pi * (4 * k - p) / (2*p) := by
    field_simp; ring
  rw [heq, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < 2*p),
    div_le_div_iff₀ (by positivity) hp']
  have hb : |(4*k-p : ℝ)| ≤ 8 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hb hpi.le]

/-- Every neighborhood of i meets the primitive roots of every sufficiently
large order. -/
theorem Complex.eventually_exists_isPrimitiveRoot_mem {S : Set ℂ} (h : S ∈ 𝓝 Complex.I) :
    ∀ᶠ p : ℕ in atTop, ∃ z ∈ S, IsPrimitiveRoot z p := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  have ht : Tendsto (fun p : ℕ => 4 * Real.pi / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with p he hp
  obtain ⟨z,hz,hd⟩ := Complex.exists_isPrimitiveRoot_near_I p hp
  exact ⟨z,hb (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hd.trans_lt he)),hz⟩
