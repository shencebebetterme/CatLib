/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:49:38 +08:00
-/
module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.ZMod

/-! # A nonconstant quadratic phase has large image -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000

theorem collision {p : ℕ} (hp : p.Prime) (k : ℕ) {x y : ℕ} (hx : x < p) (hy : y < p)
    (ne : x ≠ y) (eq : x^2+k*x ≡ y^2+k*y [MOD p]) :
    (x:ZMod p)+y+k = 0 := by
  let := Fact.mk hp
  have h : (x:ZMod p) ≠ y := by
    intro h
    exact ne (by simpa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy]
      using congrArg ZMod.val h)
  rw [← ZMod.natCast_eq_natCast_iff] at eq
  push_cast at eq
  apply (mul_eq_zero.mp (show ((x:ZMod p)-y)*(x+y+k) = 0 from by
    linear_combination eq)).resolve_left (sub_ne_zero.mpr h)

/-- A sequence in the p-th roots with constant nontrivial second ratio
cannot fit in a set of fewer than half the residues. -/
theorem quadratic {p : ℕ} (hp : p.Prime) (s : Finset ℂ) (small : 2*s.card < p)
    (x : ℕ → ℂ) (mem : ∀ n, x n ∈ s) (period : ∀ n, x n ^ p = 1)
    (a b : ℂ) (ne : a ≠ 1) (recurrence : ∀ n, x (n+1) = x n * (a^n * b)) : False := by
  let := Fact.mk hp
  have nz (n : ℕ) : x n ≠ 0 := by
    intro h
    have w := period n
    simp [h,zero_pow hp.ne_zero] at w
  have per (n : ℕ) : (a^n * b)^p = 1 := by
    have h := period (n+1)
    rw [recurrence,mul_pow,period,one_mul] at h
    exact h
  have bp : b^p = 1 := by simpa using per 0
  have ap : a^p = 1 := by simpa [mul_pow,bp] using per 1
  have ord : orderOf a = p := ((Nat.dvd_prime hp).mp
    (orderOf_dvd_of_pow_eq_one ap)).resolve_left (mt orderOf_eq_one_iff.mp ne)
  have prim : IsPrimitiveRoot a p := ord ▸ IsPrimitiveRoot.orderOf a
  have ap' : a ≠ 0 := prim.ne_zero hp.ne_zero
  obtain ⟨k,_,hk⟩ := prim.eq_pow_of_pow_eq_one
    (show (b^2/a)^p = 1 by rw [div_pow,ap,div_one,pow_right_comm,bp,one_pow])
  have b2 : b^2 = a^k*a := (div_eq_iff ap').mp hk.symm
  have formula (n : ℕ) : x n ^ 2 = x 0 ^ 2 * a^(n^2+k*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [recurrence,mul_pow,ih,mul_pow,b2,← pow_mul,← pow_succ,← pow_add,
        mul_assoc,← pow_add]
      congr 2
      ring
  obtain ⟨y,_,h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range p)
    (fun n _ => mem n) (n := 2) (by rw [Finset.card_range,mul_comm];exact small)
  obtain ⟨i,j,l,hi,hj,hl,ij,il,jl⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter,Finset.mem_range] at hi hj hl
  have step (w : ℕ) (hw : w < p ∧ x w = y) (neq : i ≠ w) : (i:ZMod p) + w + k = 0 := by
    have e := congrArg (· ^ 2) (hi.2.trans hw.2.symm)
    rw [formula i,formula w] at e
    apply collision hp k hi.1 hw.1 neq
    have eq := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp.pos,ap⟩).pow_eq_pow_iff_modEq.mp
      (mul_left_cancel₀ (pow_ne_zero _ (nz _)) e)
    rwa [ord] at eq
  have e : (j:ZMod p) = l := add_left_cancel (add_right_cancel ((step j hj ij).trans (step l hl il).symm))
  exact jl (by simpa [ZMod.val_natCast_of_lt hj.1,ZMod.val_natCast_of_lt hl.1]
    using congrArg ZMod.val e)

end CatLib.TranslationSpectrum
