/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:02:13 +08:00
-/
module

public import CatLib.Algebra.FractionSpecialization
public import CatLib.BraidGroup.Hecke.Seminormal.Specht
public import CatLib.BraidGroup.Hecke.TraceIntegral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Integral polynomials for traces in the seminormal basis

At an indeterminate the seminormal coefficients are fractions of integer
polynomials. Their denominators stay nonzero at generic parameters by
separation of contents. Since the Hecke algebra is finite, the trace is
integral and hence already an integer polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeckeAlgebra.Seminormal
open WordOperators
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u

private theorem qInt_sub_one {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (d : ℤ) :
    qInt x (d-1) = (qInt x d - 1) / x := by
  have e := qInt_add_one hx (d-1)
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hx]

section
variable {R K k : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] {φ : R →+* k} {q : K} {v : k} (h : FractionSpecializes φ q v)
include h

/-- Quantum integers specialize by the same recursion, including at one. -/
theorem specialize_qInt (hq : q ≠ 0) (hv : v ≠ 0) (d : ℤ) :
    FractionSpecializes φ (qInt q d) (qInt v d) := by
  induction d using Int.induction_on with
  | zero => simpa using (FractionSpecializes.zero (K := K) φ)
  | succ n ih =>
    rw [qInt_add_one hq, qInt_add_one hv]
    exact (FractionSpecializes.one φ).add (h.mul ih)
  | pred n ih =>
    rw [qInt_sub_one hq, qInt_sub_one hv]
    exact (ih.sub (FractionSpecializes.one φ)).div h hv

/-- A nonzero fraction specializing to a generic parameter is itself generic. -/
theorem isGeneric_of_specializes (hq : q ≠ 0) (hv : IsGeneric v) : IsGeneric q := by
  refine ⟨hq, fun d hd hz => hv.2 d hd ?_⟩
  have hs := specialize_qInt h hq hv.1 d
  rw [hz, ← map_zero (algebraMap R K)] at hs
  exact hs.eq_of_base.trans (map_zero φ)

variable (hq : IsGeneric q) (hv : IsGeneric v)
include hq hv

theorem specialize_wA (a b : ℕ × ℕ) (hab : wt v a ≠ wt v b) :
    FractionSpecializes φ (wA q (wt q) a b) (wA v (wt v) a b) := by
  have hw (c) : FractionSpecializes φ (wt q c) (wt v c) := specialize_qInt h hq.1 hv.1 _
  exact ((FractionSpecializes.one φ).add ((h.sub (FractionSpecializes.one φ)).mul (hw b))).div
    ((hw b).sub (hw a)) (sub_ne_zero.mpr hab.symm)

theorem specialize_yrep_apply {m : ℕ} (μ : YD m) (w : List (Fin (m-1)))
    (s t : Std μ.1.cells m) :
    FractionSpecializes φ
      (yrep hq μ (w.map (T _ _)).prod (Finsupp.single s 1) t)
      (yrep hv μ (w.map (T _ _)).prod (Finsupp.single s 1) t) := by
  classical
  induction w generalizing t with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, Finsupp.single_apply]
    split_ifs
    · exact FractionSpecializes.one _
    · exact FractionSpecializes.zero _
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, yrep, rep_T, sop_apply]
    have hn := wt_ne hv (ordConnected_cells μ.1) t
      (show (posR i).val = (posL i).val + 1 from rfl)
    refine ((specialize_wA h hq hv _ _ hn).mul (ih t)).add
      (((FractionSpecializes.one φ).add (specialize_wA h hq hv _ _ hn.symm)).mul ?_)
    split_ifs with he
    · exact ih _
    · exact FractionSpecializes.zero _

theorem specialize_yrep_trace {m : ℕ} (μ : YD m) (w : List (Fin (m-1))) :
    FractionSpecializes φ
      (LinearMap.trace K _ (yrep hq μ (w.map (T _ _)).prod))
      (LinearMap.trace k _ (yrep hv μ (w.map (T _ _)).prod)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K Finsupp.basisSingleOne,
    LinearMap.trace_eq_matrix_trace k Finsupp.basisSingleOne]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Finsupp.coe_basisSingleOne, Finsupp.basisSingleOne_repr]
  exact FractionSpecializes.sum _ fun i _ => specialize_yrep_apply h hq hv μ w i i

end

section
open Polynomial
local notation "Frac" => FractionRing ℤ[X]
local notation "x" => algebraMap ℤ[X] Frac X

/-- Nonvanishing of quantum integers at the indeterminate follows from
their nonvanishing at one in characteristic zero. -/
theorem isGeneric_indeterminate : IsGeneric x := by
  have hx : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℤ[X] Frac)).mpr X_ne_zero
  let φ := eval₂RingHom (Int.castRingHom ℚ) 1
  have hs : FractionSpecializes φ x 1 := by
    simpa [φ] using FractionSpecializes.of_base (K := Frac) φ X
  exact isGeneric_of_specializes hs hx ⟨one_ne_zero, fun d hd => by simp [qInt, hd]⟩

variable {m : ℕ} (μ : YD m) (w : List (Fin (m-1)))

theorem exists_tracePolynomial :
    ∃ P : ℤ[X], algebraMap ℤ[X] Frac P =
      LinearMap.trace Frac _ (yrep isGeneric_indeterminate μ (w.map (T _ _)).prod) := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  have hi := isIntegral_trace_of_rep (K := Frac) (V := Std μ.1.cells m →₀ Frac)
    (X-1 : ℤ[X]) X (n := m)
  rw [map_sub, map_one] at hi
  exact hi (yrep isGeneric_indeterminate μ) w

/-- Trace of a product of Hecke generators as a polynomial in the parameter. -/
def tracePolynomial : ℤ[X] := (exists_tracePolynomial μ w).choose

/-- The same integer polynomial computes the trace on every generic
seminormal module of a given shape. -/
theorem eval_tracePolynomial {k : Type u} [Field k] {v : k} (hv : IsGeneric v) :
    LinearMap.trace k _ (yrep hv μ (w.map (T _ _)).prod) =
      (tracePolynomial μ w).eval₂ (Int.castRingHom k) v := by
  let φ := eval₂RingHom (Int.castRingHom k) v
  have hs : FractionSpecializes φ x v := by
    simpa [φ] using FractionSpecializes.of_base (K := Frac) φ X
  have h := specialize_yrep_trace hs isGeneric_indeterminate hv μ w
  rw [← (exists_tracePolynomial μ w).choose_spec] at h
  exact h.eq_of_base

end
end CatLib.HeckeAlgebra.Seminormal
