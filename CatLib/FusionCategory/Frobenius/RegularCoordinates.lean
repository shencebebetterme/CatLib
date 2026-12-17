/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:29:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitConstant
public import CatLib.FusionCategory.Frobenius.MixedTuple

/-! # Matrix entries of the mixed tensor action

A matrix entry has denominator exponent zero. An inverse entry has
exponent one by the adjugate identity. Products, finite sums and
contraction with coordinates give lifts of all mixed tensor entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial Cayley PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I S : Type*} {K : Type*} [Field K] {w : AbsoluteValue K ℝ≥0}

theorem integral_adjugate (hw : IsNonarchimedean w) {r : ℕ} (i j : Fin r) :
    IntegralCoeffs w ((generic (Fin r) K).adjugate i j) := by
  intro a
  rw [Matrix.adjugate_apply, Matrix.det_apply', coeff_sum]
  refine Polarization.sum_unit hw fun σ _ => ?_
  rw [← map_intCast (C : K →+* Poly (Fin r) K), coeff_C_mul, map_mul]
  apply mul_le_one'
  · refine hw.apply_intCast_le_one (by simp) (map_one w) fun x => ?_
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_
    rw [← map_pow, ← map_pow, neg_sq]
  · refine IntegralCoeffs.prod hw (fun k _ => ?_) a
    by_cases h : σ k = j
    · rw [h, Matrix.updateRow_self, Pi.single_apply]
      intro b
      split
      · rw [coeff_one]; split <;> simp
      · simp
    · rw [Matrix.updateRow_ne h]
      exact IntegralCoeffs.var _

theorem fraction_inv {r : ℕ} (g : GL r K) (i j : Fin r) :
    fraction r 1 ((generic (Fin r) K).adjugate i j) g = (g⁻¹).val i j := by
  have he := (value g.val).map_adjugate (generic (Fin r) K)
  have h : (value g.val).mapMatrix (generic (Fin r) K) = g.val := by
    ext a b
    exact eval_X (f := fun x : Fin r × Fin r => g.val x.1 x.2) (a, b)
  rw [h] at he
  have e := congrArg (fun A => A i j) he
  change value g.val ((generic (Fin r) K).adjugate i j) = g.val.adjugate i j at e
  rw [fraction_apply, e, pow_one, Matrix.coe_units_inv, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

variable [Fintype I] [CharZero K] {d : I → ℕ}

def matrices (g : GroupTuple d K) : Matrices d K := fun i => (g i).val

omit [Fintype I] [CharZero K] in
theorem matrices_inv (g : GroupTuple d K) : matrices (g⁻¹) = (matrices g)⁻¹ :=
  funext fun _ => Matrix.coe_units_inv _

theorem matrix_entry (hw : IsNonarchimedean w) (i : I) (a b : Fin (d i)) :
    Regular (d := d) w 0 (fun g => matrices g i a b) := by
  have h := Regular.slot (d := d) (n := 0) hw i (X (a, b)) (IntegralCoeffs.var _)
  simpa only [fraction_apply, value, eval_X, pow_zero, div_one, matrices] using h

theorem inverse_entry (hw : IsNonarchimedean w) (i : I) (a b : Fin (d i)) :
    Regular (d := d) w 1 (fun g => (matrices g)⁻¹ i a b) := by
  have h := Regular.slot (d := d) (n := 1) hw i _ (integral_adjugate hw a b)
  simp_rw [fraction_inv] at h
  simp_rw [← matrices_inv]
  exact h

theorem power_regular (hw : IsNonarchimedean w) {n : ℕ}
    (u : GroupTuple d K → Matrices d K)
    (hu : ∀ i a b, Regular w n (fun g => u g i a b))
    {r : I → ℕ} (b c : Words d r) :
    Regular w (∑ i, ∑ _ : Fin (r i), n) (fun g => tensorPower r (u g) b c) := by
  have h (i : I) := Regular.prod (s := univ) hw (fun _ : Fin (r i) => n)
    (f := fun j g => u g i (b i j) (c i j)) (fun j _ => hu i _ _)
  have e := Regular.prod (s := univ) hw (fun i => ∑ _ : Fin (r i), n)
    (f := fun i => ∏ j, fun g => u g i (b i j) (c i j)) (fun i _ => h i)
  simpa only [Finset.prod_fn, tensorPower, Matrix.of_apply] using e

variable {p q : S → I → ℕ}

def act (p q : S → I → ℕ) (g : GroupTuple d K) (y : Entry d p q → K) :=
  changeBasis p q (matrices g) y

omit [CharZero K] in
theorem act_mul (p q : S → I → ℕ) (g h : GroupTuple d K) (y : Entry d p q → K) :
    act p q g (act p q h y) = act p q (g*h) y := by
  apply part_ext
  intro s
  simp only [act, part_change, ← matrices_inv, mul_inv_rev]
  simp only [show ∀ a b : GroupTuple d K, matrices (a*b) = matrices a * matrices b from fun _ _ => rfl,
    tensorPower_mul, Matrix.mul_assoc]

theorem act_lifts (hw : IsNonarchimedean w) (z : Entry d p q) :
    Lifts w (fun g y => act p q g y z) := by
  obtain ⟨s, a, b⟩ := z
  change Lifts w (fun g y => part (changeBasis p q (matrices g) y) s a b)
  simp only [part_change, Matrix.mul_apply]
  refine Lifts.sum hw (fun j g y => (∑ i, tensorPower (p s) (matrices g) a i *
    part y s i j) * tensorPower (q s) (matrices g)⁻¹ j b) (fun j _ => ?_)
  refine Lifts.mul ?_ (Lifts.coeff hw
    (power_regular hw (fun g => (matrices g)⁻¹) (inverse_entry hw) j b)) hw
  exact Lifts.sum hw (fun i g y => tensorPower (p s) (matrices g) a i * part y s i j)
    fun i _ => (Lifts.coeff hw (power_regular hw matrices (matrix_entry hw) a i)).mul
      (Lifts.var hw (⟨s, i, j⟩ : Entry d p q)) hw

end CatLib.Frobenius.Reynolds
