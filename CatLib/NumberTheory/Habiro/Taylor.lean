/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Evaluation
public import CatLib.NumberTheory.Habiro.Vanishing
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Taylor expansion in the Habiro ring at an arbitrary root of unity
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion

section Taylor

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ζ : A}

/-- The coefficient of `(q - ζ)^k` in the expansion of an element of the Habiro ring at an
element `ζ` of finite multiplicative order of a commutative ring `A`. It is read off from the
class modulo `(q)_n` for `n = (k + 1) * ord(ζ)`: it is the coefficient of `X^k` in `p(X + ζ)`
for any polynomial `p` in that class, which is well defined because `(q)_n` is divisible by
`(q - ζ)^i` once `n ≥ i * ord(ζ)`. -/
def taylorCoeff (ζ : A) (hζ : IsOfFinOrder ζ) (k : ℕ)
    (f : HabiroRing R) : A :=
  Quotient.liftOn' (proj ((k + 1) * orderOf ζ) f)
    (fun p : R[X] => (Polynomial.taylor ζ (p.map (algebraMap R A))).coeff k)
    fun _ _ h => coeff_taylor_eq_of_sub_mem_qPochhammerIdeal hζ le_rfl
      ((Submodule.quotientRel_def _).mp h) (Nat.lt_succ_self k)

/-- `taylorCoeff ζ hζ k f` is the coefficient of `X^k` in `p(X + ζ)` for any polynomial `p`
representing `f` modulo `(q)_n`, for any `n ≥ (k + 1) * ord(ζ)`. -/
theorem taylorCoeff_eq (hζ : IsOfFinOrder ζ) {k n : ℕ}
    (hn : (k + 1) * orderOf ζ ≤ n) {f : HabiroRing R} {p : R[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    taylorCoeff ζ hζ k f = (Polynomial.taylor ζ (p.map (algebraMap R A))).coeff k := by
  rw [taylorCoeff, proj_eq_mk_of_le hn hp]
  rfl

/-- Taylor expansion at a root of unity, with variable `q - ζ`. -/
def taylor (ζ : A) (hζ : IsOfFinOrder ζ) :
    HabiroRing R →+* PowerSeries A where
  toFun f := PowerSeries.mk fun k => taylorCoeff ζ hζ k f
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, taylorCoeff_eq hζ le_rfl (p := 1) (map_one _), Polynomial.map_one,
      Polynomial.taylor_one, Polynomial.coeff_C, PowerSeries.coeff_one]
  map_mul' f g := by
    ext k
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj ((k + 1) * orderOf ζ) f)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (proj ((k + 1) * orderOf ζ) g)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      taylorCoeff_eq hζ le_rfl (p := p * r) (by rw [map_mul, ← hp, ← hr, map_mul]),
      Polynomial.map_mul, Polynomial.taylor_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      taylorCoeff_eq hζ (Nat.mul_le_mul_right _ (by omega)) hp.symm,
      taylorCoeff_eq hζ (Nat.mul_le_mul_right _ (by omega)) hr.symm]
  map_zero' := by
    ext k
    rw [PowerSeries.coeff_mk, taylorCoeff_eq hζ le_rfl (p := 0) (map_zero _), Polynomial.map_zero,
      map_zero, Polynomial.coeff_zero, map_zero]
  map_add' f g := by
    ext k
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj ((k + 1) * orderOf ζ) f)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (proj ((k + 1) * orderOf ζ) g)
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      taylorCoeff_eq hζ le_rfl (p := p + r) (by rw [map_add, ← hp, ← hr, map_add]),
      taylorCoeff_eq hζ le_rfl hp.symm, taylorCoeff_eq hζ le_rfl hr.symm,
      Polynomial.map_add, map_add, Polynomial.coeff_add]

/-- The `k`-th coefficient of `ι_ζ(x)` is `taylorCoeff ζ hζ k x`. -/
theorem coeff_taylor (hζ : IsOfFinOrder ζ) (k : ℕ) (x : HabiroRing R) :
    PowerSeries.coeff k (taylor ζ hζ x) = taylorCoeff ζ hζ k x :=
  PowerSeries.coeff_mk k fun k => taylorCoeff ζ hζ k x

/-- The `k`-th coefficient of `ι_ζ(x)` is computed from any component of level
`n ≥ (k + 1) * orderOf ζ` and any polynomial representing it. -/
theorem coeff_taylor_eq (hζ : IsOfFinOrder ζ) {k n : ℕ} (hn : (k + 1) * orderOf ζ ≤ n)
    {x : HabiroRing R} {p : R[X]} (hp : proj n x = Ideal.Quotient.mk _ p) :
    PowerSeries.coeff k (taylor ζ hζ x) =
      (Polynomial.taylor ζ (p.map (algebraMap R A))).coeff k :=
  (coeff_taylor hζ k x).trans (taylorCoeff_eq hζ hn hp)

/-- On polynomials, `ι_ζ` is `f(q) ↦ f(X + ζ)`. -/
theorem taylor_ofPolynomial (hζ : IsOfFinOrder ζ) (p : R[X]) :
    taylor ζ hζ (ofPolynomial p) =
      ((Polynomial.taylor ζ (p.map (algebraMap R A)) : A[X]) : PowerSeries A) := by
  ext k
  rw [coeff_taylor_eq hζ le_rfl (proj_ofPolynomial _ p), Polynomial.coeff_coe]

/-- The constant coefficient of `ι_ζ(x)` is `ev_ζ(x)`. -/
@[simp]
theorem constantCoeff_taylor (hζ : IsOfFinOrder ζ) (x : HabiroRing R) :
    PowerSeries.constantCoeff (taylor ζ hζ x) = eval ζ hζ x := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((0 + 1) * orderOf ζ)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor_eq hζ le_rfl hp,
    eval_eq_aeval hζ (by simp) hp, taylor_coeff_zero]
  rw [eval_map_algebraMap]

/-- Elements with the same component of level `(k + 1) * orderOf ζ` have Taylor expansions
agreeing up to degree `k`. -/
theorem coeff_taylor_congr (hζ : IsOfFinOrder ζ) {k n : ℕ} (hn : (k + 1) * orderOf ζ ≤ n)
    {x y : HabiroRing R} (h : proj n x = proj n y) :
    PowerSeries.coeff k (taylor ζ hζ x) = PowerSeries.coeff k (taylor ζ hζ y) := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x n
  rw [coeff_taylor_eq hζ hn hp, coeff_taylor_eq hζ hn (h ▸ hp)]

/-- The coefficients of `ι_ζ` on a polynomial are its divided derivatives at `ζ`. -/
theorem coeff_taylor_ofPolynomial (hζ : IsOfFinOrder ζ) (p : R[X]) (k : ℕ) :
    PowerSeries.coeff k (taylor ζ hζ (ofPolynomial p)) = aeval ζ (hasseDeriv k p) := by
  have h : hasseDeriv k (p.map (algebraMap R A)) = (hasseDeriv k p).map (algebraMap R A) := by
    ext n
    simp [hasseDeriv_coeff]
  rw [taylor_ofPolynomial, Polynomial.coeff_coe, taylor_coeff, h, aeval_def, eval₂_eq_eval_map]

/-- The coefficients of `ι_ζ(x)` lie in the subring `R[ζ]` generated by `ζ`. -/
theorem coeff_taylor_mem_adjoin (hζ : IsOfFinOrder ζ) (x : HabiroRing R) (k : ℕ) :
    PowerSeries.coeff k (taylor ζ hζ x) ∈ Algebra.adjoin R {ζ} := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((k + 1) * orderOf ζ)
  rw [coeff_taylor_congr hζ le_rfl (hp.trans (proj_ofPolynomial _ p).symm),
    coeff_taylor_ofPolynomial, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨_, rfl⟩

/-- The `k`-th coefficient of `ι_ζ (∑ₙ aₙ (q)_n)` is that of the expansion of the partial sum
`∑_{n < N} aₙ (q)_n`, for any `N ≥ (k + 1) * orderOf ζ`. -/
theorem coeff_taylor_ofSeries (hζ : IsOfFinOrder ζ) (a : ℕ → R[X]) {k N : ℕ}
    (hN : (k + 1) * orderOf ζ ≤ N) :
    PowerSeries.coeff k (taylor ζ hζ (ofSeries a)) =
      (Polynomial.taylor ζ
        ((∑ n ∈ Finset.range N, a n * qPochhammer (X : R[X]) n).map (algebraMap R A))).coeff k :=
  coeff_taylor_eq hζ hN (proj_ofSeries N a)

/-- Taylor expansion commutes with change of the target algebra. -/
theorem map_taylor {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (hζ : IsOfFinOrder ζ) (hφζ : IsOfFinOrder (φ ζ)) (x : HabiroRing R) :
    (taylor ζ hζ x).map φ.toRingHom = taylor (φ ζ) hφζ x := by
  ext k
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x ((k + 1) * orderOf ζ)
  have hle : (k + 1) * orderOf (φ ζ) ≤ (k + 1) * orderOf ζ :=
    Nat.mul_le_mul_left _
      (Nat.le_of_dvd hζ.orderOf_pos (orderOf_map_dvd φ.toRingHom.toMonoidHom ζ))
  rw [PowerSeries.coeff_map, coeff_taylor_congr hζ le_rfl (hp.trans (proj_ofPolynomial _ p).symm),
    coeff_taylor_congr hφζ hle (hp.trans (proj_ofPolynomial _ p).symm),
    coeff_taylor_ofPolynomial, coeff_taylor_ofPolynomial, aeval_algHom_apply]
  rfl

end Taylor

/-- The polynomial map is injective over every commutative coefficient ring. -/
theorem ofPolynomial_injective {R : Type*} [CommRing R] : Function.Injective (ofPolynomial (R := R)) := by
  intro p q h
  have he := congrArg (taylor (R := R) (1 : R) IsOfFinOrder.one) h
  rw [taylor_ofPolynomial, taylor_ofPolynomial, Polynomial.coe_inj] at he
  simpa using Polynomial.taylor_injective _ he

end CatLib.HabiroRing
