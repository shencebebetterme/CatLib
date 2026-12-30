/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:05:01 +08:00
-/
import CatLib.FusionCategory.Frobenius.ColoredCoordinates
import Lean.Util.CollectAxioms

/-! Regression checks for colored configurations and point interpolation. -/

open CatLib.Frobenius.External.Companion ColoredCoordinates Polynomial
open scoped Classical

example {I : Type 1} (w : Fin 5 → I) : Fintype.card (Coord w) = 5 := card w

example {n : ℕ} {k : Type} [Field k] {I : Type 1} (w : Fin n → I)
    (z : Fin n → k) (i j : Fin n) (h : i ≠ j) (e : z i = z j) :
    MvPolynomial.aeval (encode w z) (divisor w k) = 0 := by
  by_contra ne
  exact h ((distinct w z).mp ne e)

/-- A rational point with two conjugate roots over the quadratic extension. -/
example (w : Fin 2 → Unit) :
    ∃ x : Coord w → ZMod 3, MvPolynomial.aeval x (divisor w (ZMod 3)) ≠ 0 ∧
      ∀ z : Fin 2 → ZMod 3, encode w z ≠ x := by
  let p : (ZMod 3)[X] := X^2 - C 2
  have mon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have deg : p.natDegree = 2 := by simp [p]
  obtain ⟨x,hx⟩ := monochrome w (by decide) (fun _ _ => rfl) p mon deg
  refine ⟨x,(mem w x).mpr ?_,?_⟩
  · rw [hx]
    exact separable_X_pow_sub_C (n := 2) _ (by decide) (by decide)
  intro z eq
  rw [← eq,product_encode] at hx
  have h : eval (z 0) p = 0 := by
    rw [← hx,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  have no : ∀ a : ZMod 3, a^2 - 2 ≠ 0 := by decide
  exact no _ (by simpa [p] using h)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : ∃ d : ℕ+, Nonempty (Affine.Point (divisor (fun i : Fin 4 => i) (ZMod 5)) 5 d) :=
  has_point _ (by rw [Nat.card_zmod]; decide)

open Lean in
run_cmd do
  for name in [``Affine.interpolate, ``Affine.pullback_degree, ``Affine.through_open,
      ``Affine.Classes.lists, ``Affine.Classes.interpolate_points, ``evaluate,
      ``distinct, ``ColoredCoordinates.geometric, ``orbit,
      ``has_point] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
