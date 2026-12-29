/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:43:19 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Orbit
import Mathlib.Tactic.LinearCombination

/-! # From the real Fourier bounds to integer search intervals -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic.Orbit
open CyclicCubic Census
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {r t : ℕ} (P : Orbit r t)
local notation "L" => (Nat.lcm r t : ℝ)
local notation "Z" => (mass r t : ℝ)

/-- The estimates used by the arithmetic argument. Only the case with
shortest length nine needs to distinguish the small conductors. -/
structure Estimates (m : ℝ) : Prop where
  upper : P.values 0 ≤ cap r t
  ordinary : 7 * spread P.values⁻¹ ≤ 1
  nine : m = 9 → 9 * spread P.values⁻¹ ≤ 1 ∧
    (r = 3 → t = 4 → 21 * spread P.values⁻¹ ≤ 1 ∨ P.values 0 ≤ 360)

variable {a n : ℕ}

private theorem upper_trace (ta : tr P.scaled = a) (nn : norm P.scaled = n)
    {H : ℕ} (top : P.values 0 ≤ H) :
    a*Nat.lcm r t*H ≤ H^2 + n*mass r t*Nat.lcm r t^2 := by
  have w := P.cap_trace top
  rw [P.scale_trace,P.scale_middle,P.middle_eq,ta,nn] at w
  have v : (a : ℝ)*L*H ≤ (H:ℝ)^2 + n*Z*L^2 := by linarith
  exact_mod_cast v

private theorem ordinary (ta : tr P.scaled = a) (nn : norm P.scaled = n)
    {c : ℕ} (raw : c * spread P.values⁻¹ ≤ 1) :
    c*mass r t^2*n ≤ Nat.lcm r t^2*n + (3*c)*a := by
  have s := P.spread_eq
  rw [ta,nn] at s
  have t : (c : ℝ)*Z^2*n ≤ L^2*n + (3*c)*a := by
    have b := mul_le_mul_of_nonneg_right raw (show 0 ≤ L^2*n by positivity)
    linear_combination b + c*s
  exact_mod_cast t

theorem restrictions {m : ℕ} (e : P.Estimates m) (ta : tr P.scaled = a) (nn : norm P.scaled = n)
    (np : 0 < n) (trace : m = 9 → 36 < tr P.values) :
    Nat.lcm r t ≤ 112 ∧ n ≤ nMax (Nat.lcm r t) (mass r t) (cap r t) ∧
    aMin (Nat.lcm r t) (mass r t) n ≤ a ∧
    a ≤ aMax (Nat.lcm r t) (mass r t) (cap r t) n ∧
    (m = 9 → nine r t (Nat.lcm r t) (mass r t) n a) := by
  have total : a * Nat.lcm r t ≤ 3 * cap r t := by
    have h : tr P.values ≤ 3 * (cap r t : ℝ) := by
      unfold tr
      linarith [P.top 1,P.top 2,e.upper]
    rw [P.scale_trace,ta] at h
    exact_mod_cast h
  have real : 3*a ≤ mass r t ^ 2 * n := by
    have s := P.spread_eq
    rw [ta,nn] at s
    have b : 0 ≤ spread P.values⁻¹ * L^2 * n :=
      mul_nonneg (mul_nonneg (spread_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
    exact_mod_cast (show 3*(a:ℝ) ≤ Z^2*n by linarith)
  have f := P.ordinary ta nn (c := 7) (by simpa using e.ordinary)
  obtain ⟨i,j,k,l⟩ := ranges P.rows.period_pos np (cap_bounds r t) P.rows.bounds total
    (P.upper_trace ta nn e.upper) real f
  refine ⟨i,j,k,l,fun h => ?_⟩
  obtain ⟨w,v⟩ := e.nine (by exact_mod_cast h)
  have z := trace h
  rw [P.scale_trace,ta] at z
  refine ⟨by exact_mod_cast z,P.ordinary ta nn (c := 9) (by simpa using w),fun he hf => ?_⟩
  rcases v he hf with u|u
  · exact .inl (P.ordinary ta nn (c := 21) (by simpa using u))
  · exact .inr (P.upper_trace ta nn (H := 360) (by simpa using u))

private theorem cast_nat {x : ℝ} (p : 0 < x) (h : ∃ n : ℤ, x = n) : ∃ n : ℕ, x = n := by
  obtain ⟨n,rfl⟩ := h
  have pn : 0 ≤ n := by exact_mod_cast p.le
  exact ⟨n.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg pn]⟩

private theorem cast_dvd {u v : ℕ} (h : ∃ k : ℤ, (v : ℝ) = (u:ℝ) * k) : u ∣ v := by
  obtain ⟨k,hk⟩ := h
  exact Int.natCast_dvd_natCast.mp ⟨k,by exact_mod_cast hk⟩

private theorem disc_eq {x : Triple} {a b n : ℕ} (ta : tr x = a) (mb : middle x = b)
    (nn : norm x = n) {u : ℤ} (hu : alternant x = u) :
    u.natAbs^2 = disc a b n := by
  have h := discriminant x
  unfold spread at h
  rw [ta,mb,nn,hu] at h
  have eq : (u.natAbs : ℝ)^2 + (4*(b:ℝ)^3 + 27*(n:ℝ)^2 + 4*(a:ℝ)^3*n) =
      (a:ℝ)^2 * (b:ℝ)^2 + 18*a*b*n := by
    rw [show (u.natAbs:ℝ)^2 = (u:ℝ)^2 by
      simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_sq u)]
    linear_combination h / 27
  exact Nat.eq_sub_of_add_eq (by exact_mod_cast eq)

/-- The dimension, the two complementary codegrees and the shortest
projected length are forced by the Fourier estimates and integrality. -/
theorem spectrum {O : CyclicCubic.Order} {w : Triple} (mw : O.Minimal w)
    (scaled_mem : P.scaled ∈ O.toSubring)
    (gram : ∃ k : ℤ, norm P.values = spread w ^ 2 * k)
    (dn : ∃ k : ℤ, tr P.scaled ^ 3 = norm P.scaled * k)
    (est : P.Estimates (spread w)) (trace : spread w = 9 → 36 < tr P.values) :
    r = 7 ∧ t = 7 ∧ tr P.values = 42 ∧ norm P.values = 343 ∧ spread w = 7 := by
  have p := P.scale_pos 0
  have q := P.scale_pos 1
  have u := P.scale_pos 2
  obtain ⟨a,ta⟩ := cast_nat (show 0 < tr P.scaled by unfold tr; positivity) (O.trace_int scaled_mem)
  have pn : 0 < norm P.scaled := by unfold norm; positivity
  obtain ⟨n,nn⟩ := cast_nat pn (O.norm_int scaled_mem)
  have np : 0 < n := by rw [nn] at pn; exact_mod_cast pn
  have mb : middle P.scaled = ((mass r t * n : ℕ) : ℝ) := by rw [P.middle_eq,nn,Nat.cast_mul]
  obtain ⟨m,sm⟩ := O.spread_nat mw.mem
  obtain ⟨δ,hd⟩ := O.alternant_int scaled_mem
  have dp : 0 < δ.natAbs := Int.natAbs_pos.mpr fun h =>
    (O.nonsingular scaled_mem P.scale_spread).2 (by rw [hd,h,Int.cast_zero])
  have mg : m = 7 ∨ m = 9 ∨ 12 < m := by
    have h := O.spread_gap mw.mem mw.pos
    rw [sm] at h
    exact_mod_cast h
  have sd : m ∣ a^2 - 3*mass r t*n := by
    obtain ⟨f,hf⟩ := O.spread_nat scaled_mem
    have eq : f + 3*mass r t*n = a^2 := by
      have v : (f:ℝ) + 3*Z*n = (a:ℝ)^2 := by
        rw [← hf,spread,P.middle_eq,nn,ta]
        ring
      exact_mod_cast v
    rw [← eq,Nat.add_sub_cancel]
    apply cast_dvd
    rw [← sm,← hf]
    exact mw.spread_multiple scaled_mem
  have ad : m ∣ δ.natAbs := by
    obtain ⟨j,hj⟩ := mw.alternant_multiple scaled_mem
    rw [hd,sm] at hj
    have e : (m:ℤ) ∣ δ := ⟨j,by exact_mod_cast hj⟩
    simpa using Int.natAbs_dvd_natAbs.mpr e
  have gd : m^2 ∣ Nat.lcm r t ^ 3*n := by
    apply cast_dvd
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← nn,← sm,← P.scale_norm]
    exact gram
  have nd : n ∣ a^3 := by
    apply cast_dvd
    rw [Nat.cast_pow,← ta,← nn]
    exact dn
  rw [sm] at est trace
  obtain ⟨il,ib,al,au,nm⟩ := P.restrictions est ta nn np fun h => trace (by exact_mod_cast h)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := exhaust P.rows.low P.rows.ord P.rows.three P.rows.four
    rfl rfl il np ib al au nd dp (disc_eq ta mb nn hd) mg gd ad sd nm
  simp only [P.scale_trace,P.scale_norm,nn,ta,sm]
  norm_num

end CatLib.RankFive.Cubic.Orbit
