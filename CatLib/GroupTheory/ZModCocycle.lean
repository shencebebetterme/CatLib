/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:50:45 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Cyclic cocycles in residue coordinates

A phase of periods `N²` and `2N` gives a cocycle with the canonical lift of
`ZMod N`. Its pointed model is modular whenever the square of the phase
has exact order `N`.
-/

@[expose] public section
namespace CatLib.AbelianThreeCocycle

open Multiplicative

variable {N : ℕ} [NeZero N] {A : Type*} [CommGroup A]

/-- The carry in the canonical lift of a sum is a multiple of the modulus. -/
theorem zmod_carry (x y : Multiplicative (ZMod N)) :
    (N : ℤ) ∣ (x.toAdd.val : ℤ) + y.toAdd.val - (x * y).toAdd.val := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
    toAdd_mul, sub_self]

/-- The cyclic cocycle with crossing `p^(xy)` on the least representatives. -/
def ofZMod (N : ℕ) [NeZero N] (p : A)
    (sq : p ^ ((N : ℤ) * N) = 1) (twice : p ^ ((2 : ℤ) * N) = 1) :
    cocycles (Multiplicative (ZMod N)) A :=
  ofCyclicLift N (fun x => x.toAdd.val) p sq twice zmod_carry

variable {p : A} (sq : p ^ ((N : ℤ) * N) = 1) (twice : p ^ ((2 : ℤ) * N) = 1)

theorem ofZMod_crossing (x y : Multiplicative (ZMod N)) :
    (ofZMod N p sq twice).val.2 x y = p ^ (x.toAdd.val * y.toAdd.val) := by
  change p ^ ((x.toAdd.val : ℤ) * y.toAdd.val) = _
  rw [← Nat.cast_mul, zpow_natCast]

variable {k : Type*} [Field k] {q : kˣ}
    (h₁ : q ^ ((N : ℤ) * N) = 1) (h₂ : q ^ ((2 : ℤ) * N) = 1)

theorem ofZMod_polar (x y : Multiplicative (ZMod N)) :
    polarization (Laws.preMetricForm (ofZMod N q h₁ h₂).property).q x y =
      (q ^ 2) ^ (x.toAdd.val * y.toAdd.val) := by
  let v := ofZMod N q h₁ h₂
  change v.val.2 (x*y) (x*y) / (v.val.2 x x * v.val.2 y y) = _
  rw [diagonal_mul v.property, mul_div_cancel_left]
  dsimp only [v]
  rw [ofZMod_crossing, ofZMod_crossing, mul_comm y.toAdd.val,
    ← pow_mul, two_mul, pow_add]

/-- Testing the polarization against the class of one detects the radical. -/
theorem ofZMod_isMetric (h : IsPrimitiveRoot (q ^ 2) N) :
    (Laws.preMetricForm (ofZMod N q h₁ h₂).property).IsMetric := by
  intro x hx
  have he := hx (ofAdd 1)
  rw [ofZMod_polar, h.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff] at he
  apply toAdd.injective
  simpa using he

end CatLib.AbelianThreeCocycle
