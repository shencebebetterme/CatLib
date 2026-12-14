module

public import CatLib.Modular.WZW.TypeCPhase
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Reverse

/-! # Laurent elementary characters and interpolation points in type C -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Polynomial Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
local notation "T" => DynkinType.C n hn

def kernel (b : Fin n → ℕ) (z : ℂ) : ℂ :=
  ∏ j, ((1 + z * letter hn k b j) * (1 + z * (letter hn k b j)⁻¹))

def quadratic (x : ℂ) : ℂ[X] := (1 + X*C x) * (1 + X*C x⁻¹)

def poly (b : Fin n → ℕ) : ℂ[X] := ∏ j, quadratic (letter hn k b j)

def elementary (b : Fin n → ℕ) (m : ℕ) : ℂ := (poly hn k b).coeff m

theorem eval_poly (b : Fin n → ℕ) (z : ℂ) : (poly hn k b).eval z = kernel hn k b z := by
  simp only [poly, kernel, quadratic, eval_prod, eval_mul, eval_add, eval_one, eval_X, eval_C]

theorem elementary_zero (b : Fin n → ℕ) : elementary hn k b 0 = 1 := by
  rw [elementary, coeff_zero_eq_eval_zero, eval_poly]
  simp [kernel]

theorem quadratic_eq {x : ℂ} (hx : x ≠ 0) :
    quadratic x = 1 + X * C (x+x⁻¹) + X^2 := by
  have he : C x * C x⁻¹ = (1 : ℂ[X]) := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rw [quadratic,map_add]
  linear_combination X^2 * he

private theorem linear_ne_zero {x y : ℂ} (hx : x ≠ 0) :
    1 + (-1 / x) * y ≠ 0 ↔ y ≠ x := by
  rw [neg_div, neg_mul, ← sub_eq_add_neg, one_div, sub_ne_zero, ne_eq, eq_comm,
    show x⁻¹ * y = 1 ↔ y = x from ⟨fun e =>
      mul_left_cancel₀ (inv_ne_zero hx) (e.trans (inv_mul_cancel₀ hx).symm),
      by rintro rfl; exact inv_mul_cancel₀ hx⟩]

/-- Evaluating at the root attached to the i-th letter kills both
orientations of all steps except those along coordinate i. -/
theorem kernel_shift (a : Weight (T) k) (b : Fin n → ℕ) (i j : Fin n)
    (h : (fun l => (b l : ℤ)) = a.degree + eps j ∨
      (fun l => (b l : ℤ)) = a.degree + (-eps j)) :
    kernel hn k b (-1 / letter hn k a.val i) ≠ 0 ↔ i = j := by
  have shift (l : Fin n) (hl : l ≠ j) : letter hn k b l = letter hn k a.val l := by
    rcases h with h|h
    · rw [letter_shift hn k a.val b j h, ite_eq_right hl, mul_one]
    · rw [letter_shift_neg hn k a.val b j h, ite_eq_right hl, mul_one]
  have huv : letter hn k b j ≠ letter hn k a.val j := by
    rcases h with h|h
    · rw [letter_shift hn k a.val b j h, ite_eq_left rfl]
      exact fun e => v_ne_one hn k
        (mul_left_cancel₀ (letter_ne_zero hn k _ _) (e.trans (mul_one _).symm))
    rw [letter_shift_neg hn k a.val b j h, ite_eq_left rfl]
    intro e
    have he : (v hn k)⁻¹ = 1 := mul_left_cancel₀ (letter_ne_zero hn k _ _)
      (e.trans (mul_one _).symm)
    exact v_ne_one hn k (inv_eq_one.mp he)
  have hbound : position b j ≤ (T).shiftedLevel k := by
    have he := position_bound hn k a j
    rcases h with h|h
    · rw [position_shift a.val b j h, ite_eq_left rfl]; omega
    have hb : a.degree = (fun l => (b l : ℤ)) + eps j := by rw [h,neg_add_cancel_right]
    have := position_shift b a.val j hb j
    omega
  rw [kernel, prod_ne_zero_iff]
  constructor
  · intro hp
    by_contra hne
    exact (linear_ne_zero (letter_ne_zero hn k _ _)).mp
      (left_ne_zero_of_mul (hp i (mem_univ _))) (shift i hne)
  rintro rfl l _
  apply mul_ne_zero
  · rw [linear_ne_zero (letter_ne_zero hn k _ _)]
    by_cases e : l = i
    · exact e.symm ▸ huv
    rw [shift l e]
    exact (letter_injective hn k a).ne e
  rw [linear_ne_zero (letter_ne_zero hn k _ _)]
  by_cases e : l = i
  · subst l
    intro he
    have he' : v hn k ^ (position a.val i + position b i) = v hn k ^ 0 := by
      rw [pow_add, ← letter_eq, ← letter_eq, ← he, inv_mul_cancel₀ (letter_ne_zero hn k _ _),pow_zero]
    have hp := position_pos a.val i
    have hq := position_bound hn k a i
    have := (v_primitive hn k).pow_inj (by omega) (by omega) he'
    omega
  rw [shift l e]
  exact (letter_ne_inv hn k a i l).symm

end CatLib.WZW.TypeC
