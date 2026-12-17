/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:25:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProductAverage

/-! # Integral regular functions and determinant denominators

Addition preserves the chosen denominator. Multiplication adds exponents,
and multiplying numerator and denominator by the same determinant powers
allows finite families to share a common exponent.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial Cayley Polarization
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {I ι : Type*} {K : Type*} [Field K] {w : AbsoluteValue K ℝ≥0}

namespace IntegralCoeffs
variable {f g : MvPolynomial ι K}

theorem mul (hf : IntegralCoeffs w f) (hg : IntegralCoeffs w g) (hw : IsNonarchimedean w) :
    IntegralCoeffs w (f * g) := by
  intro a
  rw [coeff_mul]
  refine sum_unit hw fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hf _) (hg _)

theorem prod {s : Finset I} {f : I → MvPolynomial ι K} (hw : IsNonarchimedean w)
    (hf : ∀ i ∈ s, IntegralCoeffs w (f i)) :
    IntegralCoeffs w (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro a
    rw [prod_empty, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj))) hw

theorem var (i : ι) : IntegralCoeffs w (X i) := by
  intro a
  rw [X, coeff_monomial]
  split <;> simp

end IntegralCoeffs

variable [Fintype I] {d : I → ℕ} {n m : ℕ}

namespace Regular

variable {f g : GroupTuple d K → K}

theorem mul (hf : Regular w n f) (hg : Regular w m g) (hw : IsNonarchimedean w) :
    Regular w (n + m) (f * g) := by
  induction hf with
  | add _ _ i j => rw [add_mul]; exact i.add j
  | pure c hc F hF =>
    induction hg with
    | add _ _ i j => rw [mul_add]; exact i.add j
    | pure t ht H hH =>
      have he : (c • separated n F) * (t • separated m H) =
          (c*t) • separated (d := d) (n+m) (fun i => F i * H i) := by
        funext x
        simp only [Pi.mul_apply, Pi.smul_apply, separated, fraction_mul, smul_eq_mul,
          prod_mul_distrib]
        ac_rfl
      rw [he]
      exact .pure _ (by rw [map_mul]; exact mul_le_one' hc ht) _
        (fun i => (hF i).mul (hH i) hw)

variable [CharZero K]

theorem const (hw : IsNonarchimedean w) (n : ℕ) {c : K} (hc : w c ≤ 1) :
    Regular (d := d) w n (fun _ => c) := by
  have he : (fun _ : GroupTuple d K => c) =
      c • separated (d := d) n (fun i => D (Fin (d i)) K ^ n) := by
    ext
    simp [separated, fraction_D]
  rw [he]
  exact .pure _ hc _ (fun i => pow_coeff hw (integral_D hw _) _)

theorem zero (hw : IsNonarchimedean w) (n : ℕ) : Regular (d := d) w n 0 :=
  const hw n (c := 0) (by simp)

theorem one (hw : IsNonarchimedean w) (n : ℕ) : Regular (d := d) w n 1 :=
  const hw n (c := 1) (by simp)

theorem mono (hf : Regular w n f) (hw : IsNonarchimedean w) (h : n ≤ m) :
    Regular w m f := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hf.mul (one hw t) hw

theorem sum {s : Finset ι} {f : ι → GroupTuple d K → K} (hw : IsNonarchimedean w)
    (h : ∀ i ∈ s, Regular w n (f i)) : Regular w n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero hw n
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {s : Finset ι} {f : ι → GroupTuple d K → K} (hw : IsNonarchimedean w)
    (m : ι → ℕ) (h : ∀ i ∈ s, Regular w (m i) (f i)) :
    Regular w (∑ i ∈ s, m i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one hw _
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj))) hw

theorem slot (hw : IsNonarchimedean w) (i : I) (f : Poly (Fin (d i)) K)
    (hf : IntegralCoeffs w f) :
    Regular (d := d) w n (fun g => fraction (d i) n f (g i)) := by
  let F : ∀ j, Poly (Fin (d j)) K := Function.update (fun j => D (Fin (d j)) K ^ n) i f
  have he : (fun g : GroupTuple d K => fraction (d i) n f (g i)) = (1 : K) • separated n F := by
    rw [one_smul]
    funext x
    rw [separated, Fintype.prod_eq_single i]
    · simp [F]
    · intro j hj
      simp [F, Function.update_of_ne hj, fraction_D]
  rw [he]
  refine .pure _ (by simp) _ fun j => ?_
  by_cases h : j = i
  · subst j; simpa [F] using hf
  · rw [show F j = _ from Function.update_of_ne h _ _]
    exact pow_coeff hw (integral_D hw _) _

end Regular

end CatLib.Frobenius.Reynolds
