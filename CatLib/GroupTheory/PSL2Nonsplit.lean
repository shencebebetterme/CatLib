/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:18:28 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Order
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Prime.Factorial

/-! # The nonsplit torus of SL₂ and the Howlett–Isaacs multiplier test

A primitive (q+1)st root of unity has trace in the base field since
Frobenius exchanges it with its inverse. The corresponding companion
matrix generates a cyclic subgroup of index dividing q(q−1).
-/

public section
namespace CatLib.PSL2Prime

open Subgroup Matrix
open scoped MatrixGroups

universe w
variable {F : Type*} [Field F] [Finite F]

open Polynomial in
/-- Frobenius fixes the trace of every (q+1)st root of unity. -/
theorem root_trace (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {ζ : E} (hζ : ζ ^ (Fintype.card F + 1) = 1) :
    ∃ t : F, algebraMap F E t = ζ + ζ⁻¹ := by
  have frob : FiniteField.frobeniusAlgHom F E ζ = ζ⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa [pow_succ, FiniteField.coe_frobeniusAlgHom] using hζ)
  have fixed : (ζ + ζ⁻¹) ^ Fintype.card F = ζ + ζ⁻¹ := by
    change FiniteField.frobeniusAlgHom F E (ζ + ζ⁻¹) = _
    rw [map_add, map_inv₀, frob, inv_inv, add_comm]
  have split : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    exact Finset.card_univ
  apply split.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card)
    (i := algebraMap F E) (x := ζ + ζ⁻¹)
  simp [Polynomial.IsRoot.def, fixed]

omit [Finite F] in
/-- The vector (1, ζ) detects the order of the companion matrix. -/
theorem companion_order {E : Type*} [Field E] [Algebra F E] {ζ : E} {n : ℕ}
    (hn : n ≠ 0) (hζ : IsPrimitiveRoot ζ n) {t : F} (ht : algebraMap F E t = ζ + ζ⁻¹) :
    ∃ g : SL(2,F), n ∣ orderOf g := by
  let g : SL(2,F) := ⟨!![0, 1; -1, t], by simp [Matrix.det_fin_two]⟩
  let coord (m : SL(2,F)) := algebraMap F E (m.val 0 0) + algebraMap F E (m.val 0 1) * ζ
  have step (m : SL(2,F)) : coord (m * g) = coord m * ζ := by
    simp only [coord, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [g, ht]
    have nz := hζ.ne_zero hn
    field_simp
    ring
  have pow (r : ℕ) : coord (g ^ r) = ζ ^ r := by
    induction r with
    | zero => simp [coord, Matrix.SpecialLinearGroup.coe_one]
    | succ r ih => rw [pow_succ, step, ih, pow_succ]
  refine ⟨g, hζ.dvd_of_pow_eq_one _ ?_⟩
  rw [← pow, pow_orderOf_eq_one]
  simp [coord, Matrix.SpecialLinearGroup.coe_one]

/-- The nonsplit torus gives a cyclic subgroup of order divisible by q+1. -/
theorem nonsplit_order (F : Type*) [Field F] [Finite F] :
    ∃ g : SL(2,F), Nat.card F + 1 ∣ orderOf g := by
  let := Fintype.ofFinite F
  let E := AlgebraicClosure F
  have cast : (Fintype.card F : E) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap F E) (FiniteField.cast_card_eq_zero F)
  have : NeZero ((Fintype.card F + 1 : ℕ) : E) := ⟨by simp [cast]⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (Fintype.card F + 1)
  obtain ⟨t,ht⟩ := root_trace F hζ.pow_eq_one
  rw [Nat.card_eq_fintype_card]
  exact companion_order (Nat.succ_ne_zero _) hζ ht

/-- The projective nonsplit torus has index dividing q(q−1). -/
theorem nonsplit_index_dvd (F : Type*) [Field F] [Finite F] :
    ∃ H : Subgroup PSL(2,F), IsCyclic H ∧ H.index ∣ Nat.card F * (Nat.card F - 1) := by
  obtain ⟨g,d⟩ := nonsplit_order F
  let H := zpowers g
  let π := QuotientGroup.mk' (center SL(2,F))
  refine ⟨H.map π, isCyclic_of_surjective _ (π.subgroupMap_surjective H),
    (H.index_map_dvd (QuotientGroup.mk'_surjective _)).trans ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos (Nat.card F))
  rw [mul_right_comm (Nat.card F), ← card_sl_two, ← H.index_mul_card]
  exact mul_dvd_mul_left _ ((Nat.card_zpowers g).symm ▸ d)

theorem nonsplit_coprime {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime)
    (odd : p ≠ 2) (dvd : p ∣ q + 1) : ¬ p ∣ q * (q - 1) := by
  intro d
  rcases hp.dvd_mul.mp d with a | a
  · exact hp.not_dvd_one (by convert Nat.dvd_sub dvd a using 1; omega)
  · exact odd ((Nat.dvd_prime Nat.prime_two).mp
      (by convert Nat.dvd_sub dvd a using 1; omega) |>.resolve_left hp.ne_one)

/-- Every odd prime divisor of q+1 satisfies the multiplier test. -/
theorem nonsplit_multiplier {p : ℕ} (hp : p.Prime)
    (odd : p ≠ 2) (dvd : p ∣ Nat.card F + 1) : SatisfiesMp.{w} PSL(2,F) p := by
  obtain ⟨H,cyc,d⟩ := nonsplit_index_dvd F
  exact multiplier_of_cyclic_index H hp fun a => nonsplit_coprime Nat.card_pos hp odd dvd (a.trans d)

theorem psl_dvd_sl (F : Type*) [Field F] [Finite F] :
    Nat.card PSL(2,F) ∣ Nat.card SL(2,F) :=
  ⟨_, card_eq_card_quotient_mul_card_subgroup (center SL(2,F))⟩

/-- The characteristic gives a lower bound on the permutation degree
when the base field has prime order. -/
theorem prime_order_le_index (hF : 4 ≤ Nat.card F) (hq : (Nat.card F).Prime)
    (J : Subgroup PSL(2,F)) (proper : J ≠ ⊤) : Nat.card F ≤ J.index := by
  have : IsSimpleGroup PSL(2,F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  have d : Nat.card F ∣ Nat.card PSL(2,F) := by
    apply dvd_psl_of_dvd_sl hq (by omega)
    rw [card_sl_two, mul_assoc]
    exact dvd_mul_right _ _
  have two : 2 ∣ J.index.factorial :=
    Nat.dvd_factorial (by decide) (J.one_lt_index_of_ne_top proper)
  exact hq.dvd_factorial.mp (d.trans ((card_dvd_half_factorial_index (nonabelian hF)
    J proper).trans (Nat.div_dvd_of_dvd two)))

/-- Over a prime field the odd part of q+1 is too small to contain
the index of a proper subgroup. -/
theorem nonsplit_prime (hF : 4 ≤ Nat.card F) (hq : (Nat.card F).Prime) {p : ℕ}
    (hp : p.Prime) (odd : p ≠ 2) (dvd : p ∣ Nat.card F + 1) :
    p ∣ Nat.card PSL(2,F) ∧ SatisfiesMp.{w} PSL(2,F) p ∧ SatisfiesCp PSL(2,F) p := by
  refine ⟨dvd_psl_of_dvd_sl hp odd (by
    rw [card_sl_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd _) _),
    nonsplit_multiplier hp odd dvd, ?_⟩
  intro J sol n eq
  have low := prime_order_le_index hF hq J (proper_of_solvable hF J sol)
  have d := J.index_dvd_card.trans (psl_dvd_sl F)
  rw [eq, card_sl_two, mul_right_comm] at d
  have cop := hp.coprime_iff_not_dvd.mpr (nonsplit_coprime (by omega) hp odd dvd)
  have d' := (cop.pow_left n).dvd_of_dvd_mul_left d
  rw [eq] at low
  have high := Nat.le_of_dvd (Nat.succ_pos _) d'
  have next : p^n = Nat.card F + 1 := by
    by_contra h
    have same : p^n = Nat.card F := by omega
    rw [same] at d'
    exact hq.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp d')
  have two : 2 ∣ p^n := by
    rw [next]
    have := hq.eq_two_or_odd
    omega
  exact odd (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow two)).resolve_left
    (by decide)).symm

/-- For q = 9 the prime 5 passes the factorial test, since 9 divides
the group order but does not divide 5!/2. -/
theorem nine (hF : Nat.card F = 9) :
    5 ∣ Nat.card PSL(2,F) ∧ SatisfiesMp.{w} PSL(2,F) 5 ∧ SatisfiesCp PSL(2,F) 5 := by
  have low : 4 ≤ Nat.card F := by omega
  have : IsSimpleGroup PSL(2,F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple low
  have d : 9 ∣ Nat.card PSL(2,F) :=
    dvd_psl_of_dvd_sl_coprime (by decide) (by rw [card_sl_two, hF]; decide)
  refine ⟨dvd_psl_of_dvd_sl (by decide) (by decide) (by rw [card_sl_two,hF]; decide),
    howlettIsaacs_of_factorial (nonabelian low) (by decide) ?_ ?_⟩
  · intro sq
    have bad := sq.trans (psl_dvd_sl F)
    rw [card_sl_two, hF] at bad
    exact absurd bad (by decide)
  · exact fun fac => absurd (d.trans fac) (by decide)

end CatLib.PSL2Prime
