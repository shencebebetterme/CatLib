/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:46:21 +08:00
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.DivMod

/-! # Finite lists of possible masses for the three ordinary blocks -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Eight
set_option maxHeartbeats 1500000

structure Sizes where
  total : ℤ
  t : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

namespace Sizes

def fromDegrees (g f h : ℤ) : Sizes :=
  let D := g*f*h - 2*f*h - g*h - g*f
  ⟨g*f*h / D, f*h / D, g*h / D, g*f / D⟩

def candidates : List Sizes :=
  (List.range 19).flatMap fun (g : ℕ) =>
    (List.range 10).flatMap fun (f : ℕ) =>
      (List.range 25).filterMap fun (h : ℕ) =>
        let a := fromDegrees g f h
        if a.total ≥ 7 ∧ 0 < a.t ∧ 0 < a.c ∧ a.c ≤ a.b ∧
            a.total = 1 + 2*a.t + a.b + a.c ∧ a.t*g = a.total ∧
            a.b*f = a.total ∧ a.c*h = a.total then some a else none

private theorem quotient (a b d : ℤ) (eq : d*a = b) (nd : d ≠ 0) : b / d = a := by
  rw [← eq,Int.mul_ediv_cancel_left _ nd]

/-- For multiplicities 2,1,1, the codegrees are at most 18, 9 and 24,
where the last two are in increasing order. -/
theorem complete {N t b c : ℤ} (lo : 7 ≤ N) (tp : 0 < t) (cp : 0 < c)
    (bc : c ≤ b) (dt : t ∣ N) (db : b ∣ N) (dc : c ∣ N)
    (sum : 1 + 2*t + b + c = N) : (⟨N,t,b,c⟩ : Sizes) ∈ candidates := by
  obtain ⟨g,tg⟩ := dt
  obtain ⟨f,bf⟩ := db
  obtain ⟨h,ch⟩ := dc
  have bp : 0 < b := by omega
  have ng : 3 ≤ g := by nlinarith
  have nf : 2 ≤ f := by nlinarith
  have nh : 3 ≤ h := by nlinarith
  have t3 : 3*t ≤ N := by nlinarith
  have b2 : 2*b ≤ N := by nlinarith
  have c3 : 3*c ≤ N := by nlinarith
  have r : 12*(2*t+b) ≤ 11*N := by
    by_cases a : g = 3
    · rw [a] at tg
      have : 4 ≤ f := by nlinarith
      have : 4*b ≤ N := by nlinarith
      omega
    by_cases z : f = 2
    · rw [z] at bf
      have : 5 ≤ g := by nlinarith
      have : 5*t ≤ N := by nlinarith
      omega
    have : 4*t ≤ N := by nlinarith [show 4 ≤ g by omega]
    have : 3*b ≤ N := by nlinarith [show 3 ≤ f by omega]
    omega
  have ug : g ≤ 18 := by nlinarith [show N ≤ 18*t by omega]
  have uf : f ≤ 9 := by nlinarith [show N ≤ 9*b by omega]
  have uh : h ≤ 24 := by nlinarith [show N ≤ 24*c by omega]
  let D := g*f*h - 2*f*h - g*h - g*f
  have first : D*N = g*f*h := by
    unfold D
    linear_combination -g*f*h * sum - 2*f*h * tg - g*h * bf - g*f * ch
  have nz : D ≠ 0 := left_ne_zero_of_mul (first.trans_ne (by positivity))
  have rt : D*t = f*h := by
    apply mul_right_cancel₀ (show g ≠ 0 by omega)
    rw [mul_assoc,← tg,first]; ring
  have rb : D*b = g*h := by
    apply mul_right_cancel₀ (show f ≠ 0 by omega)
    rw [mul_assoc,← bf,first]; ring
  have rc : D*c = g*f := by
    apply mul_right_cancel₀ (show h ≠ 0 by omega)
    rw [mul_assoc,← ch,first]
  have val : fromDegrees g f h = ⟨N,t,b,c⟩ := by
    dsimp only [fromDegrees]
    rw [quotient _ _ _ first nz,quotient _ _ _ rt nz,quotient _ _ _ rb nz,quotient _ _ _ rc nz]
  refine List.mem_flatMap.mpr ⟨g.toNat,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨f.toNat,List.mem_range.mpr (by omega),List.mem_filterMap.mpr
      ⟨h.toNat,List.mem_range.mpr (by omega),?_⟩⟩⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ g by omega),Int.toNat_of_nonneg (show 0 ≤ h by omega),
    Int.toNat_of_nonneg (show 0 ≤ f by omega),val]
  exact ite_eq_left ⟨lo,tp,cp,bc,sum.symm,tg.symm,bf.symm,ch.symm⟩

end Sizes

end CatLib.IsNearIntegralAt.Eight
