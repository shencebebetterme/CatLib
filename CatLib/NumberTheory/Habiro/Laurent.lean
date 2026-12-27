/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Taylor
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Laurent expansions simultaneously computing root values and Taylor series
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion Finset
open scoped LaurentPolynomial

universe u
variable {R : Type u} {A : Type*} [CommRing R] [CommRing A]

/-- Evaluation preserves congruence at a level at least the order. -/
theorem eval_congr [Algebra R A] {ζ : A} (hζ : IsOfFinOrder ζ) {N : ℕ}
    (hN : orderOf ζ ≤ N) {x y : HabiroRing R} (h : proj N x = proj N y) :
    eval ζ hζ x = eval ζ hζ y := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk y N
  rw [eval_eq_aeval hζ hN (h.trans hp), eval_eq_aeval hζ hN hp]

/-- Equality at level `N` entails Taylor agreement to order `k` whenever
`k * orderOf ζ ≤ N`. -/
theorem taylor_sub_dvd [Algebra R A] {ζ : A} (hζ : IsOfFinOrder ζ) {k N : ℕ}
    (hN : k * orderOf ζ ≤ N) {x y : HabiroRing R} (h : proj N x = proj N y) :
    PowerSeries.X ^ k ∣ taylor ζ hζ x - taylor ζ hζ y := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_
  rw [map_sub, sub_eq_zero]
  exact coeff_taylor_congr hζ ((Nat.mul_le_mul_right _ hi).trans hN) h

/-- The polynomial variable as a unit of the completion. -/
def qUnit (R : Type*) [CommRing R] : (HabiroRing R)ˣ :=
  isUnit_ofPolynomial_X.unit

/-- Send the Laurent variable to the unit `q` of the completion. -/
def ofLaurent : R[T;T⁻¹] →+* HabiroRing R :=
  LaurentPolynomial.eval₂ (ofPolynomial.comp C) (qUnit R)

@[simp] theorem ofLaurent_toLaurent (p : R[X]) :
    ofLaurent p.toLaurent = ofPolynomial p := by
  rw [ofLaurent, LaurentPolynomial.eval₂_toLaurent]
  change eval₂ _ (ofPolynomial X) p = _
  rw [← hom_eval₂, eval₂_C_X]

/-- Functoriality of Laurent evaluation, in particular for evaluation and Taylor expansion. -/
theorem map_ofLaurent (F : HabiroRing R →+* A) (f : R →+* A) (z : Aˣ)
    (hC : ∀ x, F (ofPolynomial (C x)) = f x) (hz : F (ofPolynomial X) = z)
    (p : R[T;T⁻¹]) : F (ofLaurent p) = LaurentPolynomial.eval₂ f z p := by
  have hu : Units.map F.toMonoidHom (qUnit R) = z := Units.ext hz
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [ofLaurent, LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
      map_mul, RingHom.comp_apply, hC, ← hu, ← map_zpow]
    rfl

/-- Cyclotomic expansion using the convention `q^i - 1`. -/
def laurentSeries (c : ℕ → R[T;T⁻¹]) : HabiroRing R :=
  series fun n => (-1) ^ n * ofLaurent (c n)

theorem laurentSeries_signed (a : ℕ → R[X]) :
    laurentSeries (fun n => (-1) ^ n * (a n).toLaurent) = ofSeries a := by
  unfold laurentSeries ofSeries
  congr 1
  ext1 n
  rw [map_mul, map_pow, map_neg, map_one, ofLaurent_toLaurent,
    ← mul_assoc, ← mul_pow]
  have hh (B : Type u) [CommRing B] (y : B) : (-1 * -1) ^ n * y = y := by simp
  exact hh (HabiroRing R) (ofPolynomial (a n))

/-- Every element has two distinct series of Laurent coefficients giving the same sum. -/
theorem exists_pair_laurentSeries [Nontrivial R] (x : HabiroRing R) :
    ∃ a b : ℕ → R[T;T⁻¹], a ≠ b ∧ laurentSeries a = x ∧ laurentSeries b = x := by
  obtain ⟨p,rfl⟩ := exists_eq_ofSeries x
  let p' := fun i => p i + if i = 0 then 1 - X else if i = 1 then -1 else 0
  refine ⟨_, _, ?_, laurentSeries_signed p, (laurentSeries_signed p').trans (series_shift p)⟩
  intro he
  have h := congrFun he 1
  simp [p'] at h

/-- The first `N` terms of a Laurent expansion. -/
def partialSum (f : R →+* A) (q : Aˣ) (c : ℕ → R[T;T⁻¹]) (N : ℕ) : A :=
  ∑ n ∈ range N, LaurentPolynomial.eval₂ f q (c n) *
    ∏ i ∈ range n, ((q : A) ^ (i + 1) - 1)

theorem proj_laurentSeries (c : ℕ → R[T;T⁻¹]) (N : ℕ) :
    proj N (laurentSeries c) = proj N (partialSum (ofPolynomial.comp C) (qUnit R) c N) := by
  rw [laurentSeries, proj_series, partialSum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← proj_ofPolynomial, ← map_mul, mul_assoc, ofLaurent, map_qPochhammer]
  have h {B : Type u} [CommRing B] (y q : B) :
      (-1) ^ n * (y * qPochhammer q n) = y * ∏ i ∈ range n, (q ^ (i + 1) - 1) := by
    rw [mul_left_comm, qPochhammer_eq_neg_one_pow_mul_prod, ← mul_assoc ((-1 : B)^n), ← mul_pow]
    simp
  exact congrArg (proj N) (h (ofLaurent (c n)) (ofPolynomial X))

theorem map_partialSum (F : HabiroRing R →+* A) (f : R →+* A) (z : Aˣ)
    (hC : ∀ x, F (ofPolynomial (C x)) = f x) (hz : F (ofPolynomial X) = z)
    (c : ℕ → R[T;T⁻¹]) (N : ℕ) :
    F (partialSum (ofPolynomial.comp C) (qUnit R) c N) = partialSum f z c N := by
  simp only [partialSum, map_sum, map_mul, map_prod, map_sub, map_pow, map_one]
  refine sum_congr rfl fun n _ => ?_
  change F (ofLaurent _) * _ = _
  rw [map_ofLaurent F f z hC hz]
  simp [qUnit, hz]

theorem eval_laurentSeries [Algebra R A] (ζ : Aˣ) (hζ : IsOfFinOrder (ζ : A))
    (c : ℕ → R[T;T⁻¹]) (N : ℕ) (hN : orderOf (ζ : A) ≤ N) :
    eval (ζ : A) hζ (laurentSeries c) = partialSum (algebraMap R A) ζ c N := by
  rw [eval_congr hζ hN (proj_laurentSeries c N)]
  exact map_partialSum _ _ _ (fun x => by simp) (by simp) c N

/-- The formal expansion of the same coefficients, truncated to any prescribed precision. -/
theorem taylor_laurentSeries [Algebra R A] {ζ : A} (hζ : IsOfFinOrder ζ)
    (z : (PowerSeries A)ˣ) (hz : (z : PowerSeries A) = PowerSeries.X + PowerSeries.C ζ)
    (c : ℕ → R[T;T⁻¹]) (k N : ℕ) (hN : k * orderOf ζ ≤ N) :
    PowerSeries.X ^ k ∣ taylor ζ hζ (laurentSeries c) -
      partialSum (PowerSeries.C.comp (algebraMap R A)) z c N := by
  rw [← map_partialSum (taylor (R := R) ζ hζ) _ z]
  · exact taylor_sub_dvd hζ hN (proj_laurentSeries c N)
  · intro x
    simp [taylor_ofPolynomial]
  · simp [taylor_ofPolynomial, hz]

end CatLib.HabiroRing
