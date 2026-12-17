/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:23 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Passman–Quinn's integer trace bound

An involution J on an m-dimensional space has integral trace between
−m and m. Its restriction to a proper invariant summand has strictly
smaller trace bound. Thus tr(J) = m tr(EJ) lifts from the ground field
to an integer equality when the characteristic exceeds m².
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem rank_lt_of_fixed {P : Module.End k V} (idem : IsIdempotentElem P)
    (ne : P ≠ 1) : finrank k (range P) < finrank k V := by
  apply Submodule.finrank_lt
  intro h
  apply ne
  exact LinearMap.ext fun x => idem.mem_range_iff.mp (by rw [h]; trivial)

omit [FiniteDimensional k V] in
/-- The projector onto the negative eigenspace of an involution. -/
theorem negative_projection {J : Module.End k V} (sq : J ^ 2 = 1) (two : (2 : k) ≠ 0) :
    ∃ P : Module.End k V, IsIdempotentElem P ∧ J = 1 - (2 : k) • P := by
  let P := (2 : k)⁻¹ • (1 - J)
  refine ⟨P, ?_, by simp [P,smul_smul,two]⟩
  have eq : (1 - J) * (1 - J) = (2 : k) • (1 - J) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,← pow_two,sq,two_smul]
    abel
  change P * P = P
  unfold P
  rw [smul_mul_assoc, mul_smul_comm, eq, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ two, mul_one]

private theorem small_trace_congruence {k : Type*} [Field k] {p : ℕ} [CharP k p]
    {m a b c : ℕ} (ma : a < m) (mb : b < m) (bc : c ≤ b) (large : m ^ 2 < p)
    (tr : (m : k) - 2 * a = m * ((b : k) - 2 * c)) (nz : (m : k) - 2 * a ≠ 0) :
    a = 0 := by
  let r : ℤ := m - 2 * (a : ℤ)
  let n : ℤ := b - 2 * (c : ℤ)
  have rpos : -(m : ℤ) < r := by unfold r; omega
  have rle : r ≤ m := by unfold r; omega
  have nlo : -(m : ℤ) + 1 ≤ n := by unfold n; omega
  have nhi : n ≤ (m : ℤ) - 1 := by unfold n; omega
  have dvd : (p : ℤ) ∣ r - m*n := by
    apply (CharP.intCast_eq_zero_iff k p _).mp
    simp only [r,n,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,sub_eq_zero]
    exact tr
  have bound : (m : ℤ)^2 < p := by exact_mod_cast large
  have abslt : (r - m*n).natAbs < p := by
    have h₁ : r - m*n < p := by nlinarith [mul_le_mul_of_nonneg_left nlo (Int.natCast_nonneg m)]
    have h₂ : -(p : ℤ) < r - m*n := by nlinarith [mul_le_mul_of_nonneg_left nhi (Int.natCast_nonneg m)]
    omega
  have eq := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by simpa using abslt))
  have rn : r ≠ 0 := by
    intro h
    apply nz
    simpa [r] using congrArg ((↑) : ℤ → k) h
  have pos : n ≥ 1 := by
    by_contra! h
    have neg : n ≤ -1 := by
      by_contra! h'
      have hn : n = 0 := by omega
      exact rn (by rw [eq, hn, mul_zero])
    nlinarith [mul_le_mul_of_nonneg_left neg (Int.natCast_nonneg m)]
  have le : (m : ℤ) ≤ r := by nlinarith [mul_le_mul_of_nonneg_left pos (Int.natCast_nonneg m)]
  unfold r at le
  omega

/-- Passman–Quinn, Theorem 7, linear algebra step. A nonzero fixed vector
rules out the negative scalar involution. -/
theorem involutive_trace_bound {p : ℕ} [CharP k p] (large : finrank k V ^ 2 < p)
    {J E : Module.End k V} (sq : J ^ 2 = 1) (idem : IsIdempotentElem E) (comm : Commute E J)
    (nz : trace k V J ≠ 0) (tr : trace k V J = (finrank k V : k) * trace k V (E * J))
    {x : V} (fixed : J x = x) (xn : x ≠ 0) : J = 1 := by
  let : Nontrivial V := ⟨x,0,xn⟩
  have mpos := finrank_pos (R := k) (M := V)
  by_cases small : finrank k V = 1
  · refine LinearMap.ext fun y => ?_
    obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one small xn y
    simp [fixed]
  have big : 2 ≤ finrank k V := by omega
  have mp : finrank k V < p := by nlinarith
  have cast : ∀ a b : ℕ, a < p → b < p → (a : k) = b → a = b :=
    fun _ _ ha hb => CharP.natCast_injOn_Iio k p ha hb
  have two : (2 : k) ≠ 0 := by
    intro h
    have := cast 2 0 (by omega) (by omega) (by simpa using h)
    omega
  have proper : E ≠ 1 := by
    intro he
    rw [he,one_mul] at tr
    have eq : (finrank k V : k) = 1 := mul_right_cancel₀ nz ((one_mul _).trans tr).symm
    exact small (cast _ 1 mp (by omega) (by simpa using eq))
  obtain ⟨P, proj, eq⟩ := negative_projection sq two
  have pne : P ≠ 1 := by
    intro h
    rw [eq,h] at fixed
    have zx : (2 : k) • x = 0 := by
      change x - (2 : k) • x = x at fixed
      exact sub_eq_self.mp fixed
    exact xn ((smul_eq_zero.mp zx).resolve_left two)
  have ep : Commute E P := by
    have rel : P = (2 : k)⁻¹ • (1 - J) := by rw [eq,sub_sub_cancel,inv_smul_smul₀ two]
    rw [rel]
    exact ((Commute.one_right _).sub_right comm).smul_right _
  have prod := IsIdempotentElem.mul_of_commute ep idem proj
  have sub : range (E * P) ≤ range E := by
    rintro _ ⟨y, rfl⟩
    exact ⟨P y, rfl⟩
  rw [eq, mul_sub, mul_one, mul_smul_comm, map_sub, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, trace_one, proj.isProj_range.trace, idem.isProj_range.trace,
    prod.isProj_range.trace] at tr
  rw [eq, map_sub, map_smul, smul_eq_mul, trace_one, proj.isProj_range.trace] at nz
  have zero := small_trace_congruence (rank_lt_of_fixed proj pne) (rank_lt_of_fixed idem proper)
    (Submodule.finrank_mono sub) large tr nz
  have hz := range_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  rw [eq,hz,smul_zero,sub_zero]

end CatLib.IntegralPairing
