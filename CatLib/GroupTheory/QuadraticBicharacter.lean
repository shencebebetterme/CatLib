/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:42:11 +08:00
-/
module

public import CatLib.GroupTheory.AbelianThirdCohomology
public import Mathlib.GroupTheory.OrderOfElement

/-! # Bicharacter representatives for quadratic forms on odd-order groups

If h is the inverse of squaring on G, the bicharacter B(x,y) = b(h(x),y)
has the prescribed diagonal. The coefficients need not admit square roots.
This proves the odd-order surjectivity in EGNO 8.4.9–10.
-/

@[expose] public section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- Polarization as a homomorphism in both variables. -/
def bilinear (q : quadraticForms G A) : G →* G →* A :=
  let sym x y : polar q.val x y = polar q.val y x := by simp only [polar, mul_comm]
  MonoidHom.mk' (fun x => MonoidHom.mk' (polar q.val x) fun y z => by
    rw [sym, q.property.2, sym y x, sym z x]) fun x y =>
      MonoidHom.ext fun z => q.property.2 x y z

private theorem value_one (q : quadraticForms G A) : q.val 1 = 1 := by
  have e : polar q.val 1 1 = 1 := (bilinear q 1).map_one
  simpa [polar] using e

/-- The diagonal of the polarization is the square of the quadratic function. -/
theorem bilinear_self (q : quadraticForms G A) (x : G) : bilinear q x x = q.val x * q.val x := by
  have eq := (bilinear q x).map_inv x
  change polar q.val x x⁻¹ = (bilinear q x x)⁻¹ at eq
  rw [polar, mul_inv_cancel, value_one q, q.property.1, one_div, inv_inj] at eq
  exact eq.symm

/-- Any homomorphic choice of halves on the grading group realizes each
quadratic form as the diagonal of a bicharacter. -/
theorem exists_bicharacter_of_halves (half : G →* G) (h : ∀ x, half x * half x = x)
    (q : quadraticForms G A) : ∃ B : G →* G →* A, ∀ x, B x x = q.val x := by
  refine ⟨(bilinear q).comp half, fun x => ?_⟩
  change bilinear q (half x) x = q.val x
  conv_lhs => arg 2; rw [← h x]
  rw [map_mul]
  have e : q.val (half x * half x) = bilinear q (half x) (half x) *
      (q.val (half x) * q.val (half x)) := by
    exact (div_mul_cancel (q.val (half x * half x)) (q.val (half x) * q.val (half x))).symm
  simpa only [h x, ← bilinear_self] using e.symm

/-- In a finite group of odd order, raising to (|G|+1)/2 is a homomorphic
choice of halves and gives surjectivity of the diagonal cohomology map. -/
theorem trace_surjective_of_odd (h : Odd (Nat.card G)) : Function.Surjective (trace G A) := by
  classical
  obtain ⟨m, hm⟩ := h
  let half := powMonoidHom (α := G) (m+1)
  have hhalf (x : G) : half x * half x = x := by
    change x^(m+1) * x^(m+1) = x
    rw [← pow_add, show m+1+(m+1) = Nat.card G+1 by omega, pow_succ, pow_card_eq_one', one_mul]
  intro q
  obtain ⟨B, hB⟩ := exists_bicharacter_of_halves half hhalf q
  exact ⟨QuotientGroup.mk (ofBicharacter B), Subtype.ext (funext hB)⟩

end CatLib.AbelianThreeCocycle
