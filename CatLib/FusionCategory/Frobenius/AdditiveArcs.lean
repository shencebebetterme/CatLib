/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:04:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TruncatedVariable
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Testing a polynomial on additive arcs through a fixed point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k S E : Type} [Field k] [CommRing S] [CommRing E] {p : ℕ}
local notation "R₀" => MvPolynomial J k

/-- Translate by an additive polynomial in each variable, with
different characteristic powers allowed for different variables. -/
def arc (p : ℕ) (w : J → ℕ) (i : MvPolynomial J k →+* S) : MvPolynomial J k →+* S[X] :=
  MvPolynomial.eval₂Hom (C.comp (i.comp MvPolynomial.C)) fun j =>
    C (i (MvPolynomial.X j)) + X ^ (p ^ (w j))

theorem arc_map (w : J → ℕ) (i : R₀ →+* S) (y : S →+* E) :
    (mapRingHom y).comp (arc p w i) = arc p w (y.comp i) := by
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp [arc]

theorem arc_zero (hp : 0 < p) (w : J → ℕ) (i : R₀ →+* S) :
    (evalRingHom 0).comp (arc p w i) = i := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [arc]
  intro j
  simp [arc,zero_pow (pow_pos hp (w j)).ne']

theorem arc_detect [IsDomain E] (hp : 1 < p) (x : R₀ →+* E) {a : R₀} (ha : a ≠ 0) :
    ∃ (w : J → ℕ) (n : ℕ), cut (p^n) (arc p w x a) ≠ 0 := by
  by_contra! h
  have zero (w : J → ℕ) : arc p w x a = 0 := by
    ext j
    exact (cut_eq.mp (h w j)) j
      ((show j < 2^j from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp j))
  let f (j : J) (n : ℕ) := C (x (MvPolynomial.X j)) + X^(p^n)
  have inf (j) : (range (f j)).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b h
    have t := congrArg natDegree (add_left_cancel h)
    simp only [natDegree_X_pow] at t
    exact (pow_right_strictMono₀ hp).injective t
  let i := C.comp (x.comp (MvPolynomial.C : k →+* R₀))
  apply ha
  apply MvPolynomial.map_injective i (C_injective.comp (x.comp MvPolynomial.C).injective)
  apply MvPolynomial.funext_set (fun j => range (f j)) inf
  intro y hy
  choose w hw using fun j => hy j (mem_univ _)
  rw [map_zero,map_zero,MvPolynomial.eval_map,← show (fun j => f j (w j)) = y from funext hw]
  exact zero w

theorem lift_arc {L : Type} [Field L] [Algebra (MvPolynomial J k) L]
    (K' : Type) [Field K'] [Algebra (MvPolynomial J k) K']
    [IsFractionRing (MvPolynomial J k) K'] [Algebra K' L] [IsScalarTower (MvPolynomial J k) K' L]
    [Algebra.IsSeparable K' L]
    (hp : 0 < p) (w : J → ℕ) (n : ℕ) :
    ∃ τ : L →+* Truncated L (p^n),
      (∀ b, τ (algebraMap R₀ L b) = cut (p^n) (arc p w (algebraMap R₀ L) b)) ∧
      ∀ x, reduce (pow_pos hp n) (τ x) = x := by
  apply extend_base K' (pow_pos hp n) ((cut _).comp _)
  intro b
  rw [RingHom.comp_apply,reduce_cut]
  exact RingHom.congr_fun (arc_zero hp w _) b

end CatLib.Frobenius.External.Companion.Affine.Jets
