/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring

/-! # Finite sums of quadratic characters

Character orthogonality computes the squared modulus from the radical.
For rational quadratic forms the phase is the exponential with period two.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Finset Complex
open scoped ComplexConjugate

section Abstract

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sum of a quadratic character times the conjugate sum over a subgroup is the order of the
subgroup times the sum over its orthogonal complement. -/
theorem sum_mul_sum_conj_of_quadratic (e : G → ℂ) (he : ∀ x, conj (e x) * e x = 1)
    (hq : ∀ x y z, e (x + y + z) * e x * e y * e z = e (x + y) * e (x + z) * e (y + z))
    (H : AddSubgroup G) [Fintype H] [DecidablePred fun x => ∀ h ∈ H, e (x + h) = e x * e h] :
    (∑ x, e x) * ∑ h : H, conj (e h) =
      Fintype.card H * ∑ x with (∀ h ∈ H, e (x + h) = e x * e h), e x := by
  have he0 : ∀ x, e x ≠ 0 := fun x h => by simpa [h] using he x
  calc (∑ x, e x) * ∑ h : H, conj (e h)
      = ∑ h : H, ∑ x, e (x + h) * conj (e h) := by
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_mul]
        exact (Equiv.sum_comp (Equiv.addRight (h : G)) fun x => e x * conj (e h)).symm
    _ = ∑ x, ∑ h : H, e (x + h) * conj (e h) := sum_comm
    _ = ∑ x, if (∀ h ∈ H, e (x + h) = e x * e h) then Fintype.card H * e x else 0 := by
        refine sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rw [sum_congr rfl fun (h : H) _ => by
            rw [hx h h.2, mul_assoc, mul_comm (e h), he, mul_one]]
          simp
        · push Not at hx
          obtain ⟨h₀, hh₀, hne⟩ := hx
          set c := e (x + h₀) / (e x * e h₀) with hc
          have hc1 : c ≠ 1 := fun h => hne
            ((div_eq_one_iff_eq (mul_ne_zero (he0 x) (he0 h₀))).1 h)
          have hshift : ∀ h : G, e (x + (h + h₀)) * conj (e (h + h₀)) =
              c * (e (x + h) * conj (e h)) := by
            intro h
            refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (he0 (h + h₀)) (he0 h))
              (mul_ne_zero (he0 x) (he0 h₀))) ?_
            rw [← add_assoc, hc, div_mul_eq_mul_div]
            field_simp [he0 x, he0 h₀]
            linear_combination conj (e (h + h₀)) * e (h + h₀) * hq x h h₀ +
              e (x + h) * e (x + h₀) * e (h + h₀) * (he (h + h₀)) -
              e (x + h) * e (x + h₀) * e (h + h₀) * (he h)
          have hfix : ∑ h : H, e (x + h) * conj (e h) =
              c * ∑ h : H, e (x + h) * conj (e h) := by
            rw [mul_sum]
            calc ∑ h : H, e (x + h) * conj (e h)
                = ∑ h : H, e (x + (h + ⟨h₀, hh₀⟩ : H)) * conj (e ((h + ⟨h₀, hh₀⟩ : H) : G)) :=
                  (Equiv.sum_comp (Equiv.addRight (⟨h₀, hh₀⟩ : H)) _).symm
              _ = _ := sum_congr rfl fun h _ => hshift h
          exact (mul_eq_zero.1 (show (1 - c) * ∑ h : H, e (x + h) * conj (e h) = 0 by
            rw [sub_mul, one_mul, ← hfix, sub_self])).resolve_left (sub_ne_zero.2 hc1.symm)
    _ = _ := by rw [← sum_filter, mul_sum]

omit [Fintype G] in
/-- Summing a function pulled back along a surjection of finite groups. -/
theorem card_mul_sum_comp [Finite G] {Q : Type*} [AddCommGroup Q] [Fintype Q] [Fintype G]
    (f : G →+ Q) (hf : Function.Surjective f) (g : Q → ℂ) :
    (Fintype.card Q : ℂ) * ∑ x, g (f x) = Fintype.card G * ∑ q, g q := by
  classical
  have hfib : ∀ q, (univ.filter fun x => f x = q).card = (univ.filter fun x => f x = 0).card := by
    intro q
    obtain ⟨x₀, rfl⟩ := hf q
    exact card_bij (fun x _ => x - x₀) (by simp [sub_eq_zero]) (by simp)
      (fun y hy => ⟨y + x₀, by simpa using hy, by simp⟩)
  have hG : Fintype.card G = Fintype.card Q * (univ.filter fun x => f x = 0).card := by
    rw [← card_univ (α := G), card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp),
      sum_congr rfl fun q _ => hfib q, sum_const, smul_eq_mul, card_univ]
  rw [← sum_fiberwise univ f fun x => g (f x),
    sum_congr rfl fun q _ => sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2],
    sum_congr rfl fun q _ => sum_const _, hG, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [hfib, nsmul_eq_mul]
  push_cast
  ring

end Abstract

/-! ### The dual form of an integral matrix -/


/-- The character `q ↦ exp (πi q)` of the rational numbers. -/
def expPiI : AddChar ℚ ℂ where
  toFun q := cexp (Real.pi * I * q)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Complex.exp_add]; push_cast; ring_nf

theorem expPiI_apply (q : ℚ) : expPiI q = cexp (Real.pi * I * q) := rfl

theorem prod_expPiI {α : Type*} (s : Finset α) (f : α → ℚ) :
    ∏ i ∈ s, expPiI (f i) = expPiI (∑ i ∈ s, f i) := by
  simp only [expPiI_apply, ← Complex.exp_sum, Rat.cast_sum, mul_sum]

theorem expPiI_eq_one_iff {q : ℚ} : expPiI q = 1 ↔ ∃ k : ℤ, q = 2 * k := by
  rw [expPiI_apply, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by subst h; push_cast; ring⟩
  have h' : (q : ℂ) = ((2 * k : ℚ) : ℂ) := by
    refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) ?_
    push_cast
    linear_combination h
  exact_mod_cast h'

theorem expPiI_two_mul (k : ℤ) : expPiI (2 * k) = 1 := expPiI_eq_one_iff.2 ⟨k, rfl⟩

theorem conj_expPiI (q : ℚ) : conj (expPiI q) = expPiI (-q) := by
  rw [expPiI_apply, expPiI_apply, ← Complex.exp_conj]
  simp

theorem conj_expPiI_mul_self (q : ℚ) : conj (expPiI q) * expPiI q = 1 := by
  rw [conj_expPiI, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

end CatLib
