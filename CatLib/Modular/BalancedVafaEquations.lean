/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:31:54 +08:00
-/
module

public import CatLib.Modular.VafaEquations

import Mathlib.Tactic

/-! # Finite order for the Vafa equations without dual invariance

The product of a solution with its dual satisfies the ribbon equations.
For their quotient `x` one has `x (d i) = (x i)⁻¹`. In the equation for
`i, d i, i → i` the two channels through `i ⊗ iᘁ` cancel each other.
The remaining channel has total multiplicity `N` against `2 * N` on the
diagonal, so the same determinant argument applies.
-/

@[expose] public section
namespace CatLib.Vafa

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    {G : Type*} [CommGroup G] {θ : Fin n → G}

/-- Dualizing all four labels transports the equations to `θ ∘ d`. -/
theorem Equations.dual (h : Equations t θ) (ht : t.Laws u d)
    (comm : ∀ i j r, t i j r = t j i r) : Equations t (θ ∘ d) := by
  let e : Equiv.Perm (Fin n) := ⟨d, d, ht.dual_involutive, ht.dual_involutive⟩
  have mul (a b c) : t (d a) (d b) (d c) = t a b c :=
    (comm _ _ _).trans (ht.dual_mul _ _ _).symm
  intro i j m r
  have eq := h (d i) (d j) (d m) (d r)
  rw [← Equiv.sum_comp e, ← Equiv.prod_comp e] at eq
  simpa only [e, Equiv.coe_fn_mk, channel, mul, Function.comp_apply] using eq

private theorem finiteOrder_of_inverse_dual (ht : t.Laws u d)
    (comm : ∀ i j r, t i j r = t j i r) (dual : ∀ a, θ (d a) = (θ a)⁻¹)
    (h : Equations t θ) (i : Fin n) : IsOfFinOrder (θ i) := by
  let P (a p) := channel t a (d a) a a p
  let Q (a p) := channel t a a (d a) a p
  let N (a) := ∑ p, P a p
  have mass (a) : ∑ p, Q a p = N a := by
    unfold Q N P channel
    rw [ht.assoc a a (d a) a]
    exact Finset.sum_congr rfl fun p _ => by rw [comm a p a]
  have selfDual (a p) : P a (d p) = P a p := by
    have hd : t a (d a) p = t a (d a) (d p) := by
      simpa only [ht.dual_involutive] using ht.dual_mul a (d a) p
    have rot (b) : t b a a = t a (d a) (d b) := by
      simpa only [ht.dual_involutive] using ht.coeff_cyclic b a (d a)
    unfold P channel
    rw [rot (d p), rot p, ht.dual_involutive, hd]
  have row (a) : θ a ^ (2 * N a) = ∏ p, θ p ^ Q a p := by
    let e : Equiv.Perm (Fin n) := ⟨d, d, ht.dual_involutive, ht.dual_involutive⟩
    have cancel : (∏ p, θ p ^ P a p) = (∏ p, θ p ^ P a p)⁻¹ := by
      conv_lhs => rw [← Equiv.prod_comp e]
      simp only [e, Equiv.coe_fn_mk, dual, selfDual, inv_pow, Finset.prod_inv_distrib]
    have eq := h a (d a) a a
    have third (p) : channel t (d a) a a a p = P a p := by
      simp only [channel, P, comm (d a) a p]
    rw [pow_mul, pow_two]
    simp only [dual, mul_inv_cancel, one_mul, third, pow_add, Finset.prod_mul_distrib] at eq
    change (θ a * θ a) ^ N a = (∏ p, θ p ^ P a p) *
      (∏ p, θ p ^ Q a p) * (∏ p, θ p ^ P a p) at eq
    rw [eq, mul_right_comm]
    nth_rw 1 [cancel]
    rw [inv_mul_cancel, one_mul]
  -- Pad the diagonal by `2 * N` to reuse the dominant rows with ratio `4 : 3`.
  apply finiteOrder_of_rows θ N (fun a p => Q a p + if a = p then 2 * N a else 0) _ _ _ i
  · intro a
    have one : P a u = 1 := by simp [P, channel, ht.leftUnit, ht.coeff_unit]
    exact lt_of_lt_of_le (by omega : 0 < P a u)
      (Finset.single_le_sum (fun p _ => Nat.zero_le (P a p)) (Finset.mem_univ u))
  · intro a
    simp only [Finset.sum_add_distrib, mass, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    omega
  · intro a
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq,
      Finset.mem_univ, ite_true, ← row]
    rw [← pow_add]
    congr 1
    omega

/-- Each solution of the four-label equations on a commutative fusion table
has finite order at every label, even when `θ (d i)` differs from `θ i`. -/
theorem Equations.isOfFinOrder (h : Equations t θ) (ht : t.Laws u d)
    (comm : ∀ i j r, t i j r = t j i r) (i : Fin n) : IsOfFinOrder (θ i) := by
  have hd := h.dual ht comm
  have mul : Equations t (fun a => θ a * θ (d a)) := by
    intro a b c r
    have eq := congrArg₂ (· * ·) (h a b c r) (hd a b c r)
    simpa only [mul_pow, Finset.prod_mul_distrib, Function.comp_apply,
      mul_comm, mul_assoc, mul_left_comm] using eq
  have div : Equations t (fun a => θ a / θ (d a)) := by
    intro a b c r
    have eq := congrArg₂ (· / ·) (h a b c r) (hd a b c r)
    simpa only [div_pow, Finset.prod_div_distrib, Function.comp_apply, div_mul_div_comm] using eq
  have plus := finiteOrder_of_equations t ht comm _ (by
    intro a; simp only [ht.dual_involutive, mul_comm]) mul i
  have minus := finiteOrder_of_inverse_dual ht comm (by
    intro a; simp only [ht.dual_involutive, inv_div]) div i
  have sq : IsOfFinOrder (θ i ^ 2) := by
    convert plus.mul minus using 1
    rw [pow_two, div_eq_mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  exact (isOfFinOrder_pow.mp sq).resolve_right (by decide)

end CatLib.Vafa
