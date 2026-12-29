/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:59:55 +08:00
-/
module

public import CatLib.GroupTheory.CharacterCount
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # Fourier identities for finite abelian groups

We use the unnormalized Fourier transform with characters valued in complex units.
-/

@[expose] public section
namespace CatLib.FiniteFourier

open Finset
open scoped ComplexConjugate

theorem character_norm_one {G : Type*} [Group G] [Finite G] (η : G →* ℂˣ) (g : G) :
    ‖(η g : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := orderOf g)
  · have eq := congrArg (fun a : G => (η a : ℂ)) (pow_orderOf_eq_one g)
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using eq
  · exact (isOfFinOrder_of_finite g).orderOf_pos.ne'

variable {G : Type*} [CommGroup G] [Fintype G]

theorem finite_dual (G : Type*) [CommGroup G] [Finite G] : Finite (G →* ℂˣ) := by
  apply Nat.finite_of_card_ne_zero
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact Nat.card_pos.ne'

variable [Fintype (G →* ℂˣ)]

theorem card_dual : Fintype.card (G →* ℂˣ) = Fintype.card G := by
  simpa only [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

theorem sum_eval [DecidableEq G] (a : G) :
    ∑ η : G →* ℂˣ, (η a : ℂ) = if a = 1 then (Fintype.card G : ℂ) else 0 := by
  split
  next h => simp [h, card_dual]
  next h =>
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ h
    have eq := Equiv.sum_comp (Equiv.mulLeft φ) (fun η : G →* ℂˣ => (η a : ℂ))
    change (∑ η : G →* ℂˣ, ((φ * η) a : ℂ)) = _ at eq
    simp only [MonoidHom.mul_apply, Units.val_mul, ← mul_sum] at eq
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, eq, sub_self] :
      ((φ a : ℂ) - 1) * ∑ η : G →* ℂˣ, (η a : ℂ) = 0)).resolve_left
        (sub_ne_zero.mpr (fun ha => hφ (Units.ext ha)))

theorem sum_fourier (f : G → ℂ) :
    ∑ η : G →* ℂˣ, ∑ g, (η g : ℂ) * f g = Fintype.card G * f 1 := by
  classical
  rw [sum_comm]
  simp_rw [← sum_mul, sum_eval]
  simp

omit [Fintype (G →* ℂˣ)] in
private theorem prod_conj (η : G →* ℂˣ) (a b : G) :
    (η a : ℂ) * conj (η b : ℂ) = (η (a / b) : ℂ) := by
  rw [← div_mul_cancel₀ (η a : ℂ) (Units.ne_zero (η b)), mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, character_norm_one, map_div]
  simp

theorem parseval (f : G → ℂ) :
    ∑ η : G →* ℂˣ, ‖∑ g, (η g : ℂ) * f g‖ ^ 2 =
      Fintype.card G * ∑ g, ‖f g‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have swap (b : G) (η : G →* ℂˣ) :
      (η a : ℂ) * f a * (conj (η b : ℂ) * conj (f b)) =
        (η (a / b) : ℂ) * (f a * conj (f b)) := by
    rw [← prod_conj]
    ring
  simp_rw [swap, ← sum_mul, sum_eval, div_eq_one]
  simp

end CatLib.FiniteFourier
