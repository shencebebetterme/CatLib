/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX5
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX6.Data

/-! # Section 5, the associativity witness on 1 ⊕ X₆

The data are Table 2, its two transported unit-output rows, and the separate
contractions `bB, aH, aB, bH` and cap `P` along the path `(0,21,2,22,1)`.
The generator computes the transport and these contractions using the
authors' exact arithmetic. Here Lean forms the tensor block `J(f ⊗ f)`,
combines both sides including the cap terms, and checks all coordinates
in the basis `1, φ, i, φi` and its multiples by `√3`. The categorical
interpretation of the transport and separability are separate steps.
-/

@[expose] public section
namespace CatLib.MoritaClassification.AlgebraX6
open AlgebraX5 (Quad)
open scoped goldenRatio

/-- The path index in the authors' ordering. -/
def remote (j : Fin 525) : Contract :=
  chunks ⟨j.val / 25, by omega⟩ ⟨j.val % 25, by omega⟩

/-- `b + √3 a` times `b' + √3 a'` with denominators suppressed. -/
def Pair.mul (x y : Pair) : Pair :=
  ⟨(x.b.mul y.b).add ((Quad.scalar 3).mul (x.a.mul y.a)),
   (x.a.mul y.b).add (x.b.mul y.a)⟩

def capScalar : Quad := ⟨0,3,0,0⟩

/-- Lexicographic coordinates of the factors in the block through vertex 1. -/
def first (j : Fin 525) : Fin 19 := ⟨(j.val - 1) / 19 % 19, by omega⟩
def second (j : Fin 525) : Fin 19 := ⟨(j.val - 1) % 19, by omega⟩

/-- The unit channel occupies coordinate 0, followed by the 361 coordinates
of the `X₆` channel. All other left-bracketed entries vanish. -/
def left (j : Fin 525) : Pair :=
  if j.val = 0 then ⟨capScalar.mul (Quad.scalar (den ^ 2)), Quad.scalar 0⟩
  else if j.val < 362 then (root (first j)).mul (root (second j))
  else ⟨Quad.scalar 0, Quad.scalar 0⟩

/-- The constant and radical terms of the other bracketing. -/
def right (r : Contract) : Pair :=
  ⟨(r.bB.add ((Quad.scalar 3).mul r.aH)).add (capScalar.mul r.cap), r.aB.add r.bH⟩

/-- The nineteen equalities in the unit channel, in both sets of coefficients. -/
theorem unit_rows : ∀ j, root j = unitRemote j := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The 525 equalities in the `X₆` channel, in both sets of coefficients. -/
theorem trivalent_rows : ∀ j, left j = right (remote j) := by decide +kernel

noncomputable section

/-- The complex number represented by a pair of integral quadruples. -/
def Pair.val (x : Pair) : ℂ := x.b.val + Real.sqrt 3 * x.a.val

theorem Pair.val_mul (x y : Pair) : (x.mul y).val = x.val * y.val := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [Pair.val, Pair.mul, Quad.val_add, Quad.val_mul, Quad.val_scalar]
  norm_num
  linear_combination -(x.a.val * y.a.val) * hs

theorem cap_value : capScalar.val = 3 * (φ : ℂ) := by
  norm_num [capScalar, Quad.val]

theorem cap_ne_zero : capScalar.val ≠ 0 := by
  rw [cap_value]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.goldenRatio_ne_zero)

private theorem den_ne : (den : ℂ) ≠ 0 := by norm_num [den]

/-- Root trivalent coefficient `fⱼ` of Table 2. -/
def f (j : Fin 19) : ℂ := (root j).val / den

/-- The inserted row `J(f ⊗ f)` with support in coordinates 1 through 361. -/
def tensorBlock (j : Fin 525) : ℂ :=
  if 0 < j.val ∧ j.val < 362 then f (first j) * f (second j) else 0

/-- The transported product `f · (B + √3 H)`, evaluated from the four
individual contractions and divided by their common denominator. -/
def transportedProduct (j : Fin 525) : ℂ :=
  let r := remote j
  (r.bB.val + 3 * r.aH.val + Real.sqrt 3 * (r.aB.val + r.bH.val)) / (den : ℂ) ^ 2

def transportedCap (j : Fin 525) : ℂ := (remote j).cap.val / (den : ℂ) ^ 2

/-- The unit-output associativity equations over `ℂ`. -/
theorem unit_output (j : Fin 19) : f j = (unitRemote j).val / den := by
  rw [f, unit_rows j]

private theorem left_value (j : Fin 525) :
    (left j).val / (den : ℂ) ^ 2 =
      tensorBlock j + capScalar.val * (if j.val = 0 then 1 else 0) := by
  by_cases z : j.val = 0
  · simp only [left, z, ↓reduceIte, Pair.val, Quad.val_mul, Quad.val_scalar,
      Nat.cast_pow, Nat.cast_zero, mul_zero, add_zero, tensorBlock, lt_self_iff_false,
      false_and, zero_add, mul_one]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 den_ne)
  by_cases b : j.val < 362
  · have p : 0 < j.val := by omega
    simp only [left, z, b, ↓reduceIte, Pair.val_mul, tensorBlock, p, and_self, f,
      mul_zero, add_zero, div_mul_div_comm, pow_two]
  simp [left, z, b, Pair.val, tensorBlock]

private theorem right_value (j : Fin 525) :
    (right (remote j)).val / (den : ℂ) ^ 2 =
      transportedProduct j + capScalar.val * transportedCap j := by
  simp only [right, Pair.val, Quad.val_add, Quad.val_mul, Quad.val_scalar,
    transportedProduct, transportedCap]
  push_cast
  ring

/-- The `X₆`-output equations over `ℂ`, with `λ = 3φ` on the unit summand. -/
theorem trivalent_output (j : Fin 525) :
    tensorBlock j + 3 * (φ : ℂ) * (if j.val = 0 then 1 else 0) =
      transportedProduct j + 3 * (φ : ℂ) * transportedCap j := by
  rw [← cap_value, ← left_value, trivalent_rows, right_value]

end

end CatLib.MoritaClassification.AlgebraX6
