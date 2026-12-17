/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Integral obstruction for the simultaneous twisted action

We retain nine rows of the Gram of simultaneous module functors.
The rows in order are H labels 0, 1, 2, 4, exceptional labels 0, 1, 5,
H label 23 and exceptional label 6. The boolean records the action of
the induced permutation on the exceptional ring.

After a change of integral basis the first seven pivots have norms
at most eight. The other two rows are determined by linear relations.
Each column x of a factor satisfies xᵀ T⁻¹ x ≤ 1 for the pivot Gram T.
For each quadratic form q below its total over all columns is prescribed
by the Gram. Once nonnegativity is checked on the bounded columns, that
total gives a bound on each value and hence a smaller set of candidates.
-/

@[expose] public section
namespace CatLib.MoritaClassification.TwistedGram
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def block (sw : Bool) : Matrix (Fin 9) (Fin 9) ℤ :=
  if sw then !![
  8,4,4,1,2,5,12,13,28;
  4,7,2,3,1,10,21,19,44;
  4,2,7,3,1,10,21,34,44;
  1,3,3,8,3,15,33,45,72;
  2,1,1,3,3,5,13,18,27;
  5,10,10,15,5,36,73,105,160;
  12,21,21,33,13,73,167,228,347;
  13,19,34,45,18,105,228,389,492;
  28,44,44,72,27,160,347,492,753]
  else !![
  8,4,4,1,2,5,12,13,28;
  4,7,2,3,1,10,21,19,44;
  4,2,7,3,1,10,21,34,44;
  1,3,3,8,3,15,33,45,72;
  2,1,1,3,7,7,13,18,27;
  5,10,10,15,7,36,75,105,160;
  12,21,21,33,13,75,163,228,347;
  13,19,34,45,18,105,228,389,492;
  28,44,44,72,27,160,347,492,753]

def pivot (sw : Bool) : Matrix (Fin 7) (Fin 7) ℤ :=
  if sw then !![
  8,4,4,1,2,2,0;
  4,7,2,3,1,1,0;
  4,2,7,3,1,1,0;
  1,3,3,8,3,-1,3;
  2,1,1,3,3,-1,2;
  2,1,1,-1,-1,3,-2;
  0,0,0,3,2,-2,8]
  else !![
  8,4,4,1,2,2,0;
  4,7,2,3,1,1,0;
  4,2,7,3,1,1,0;
  1,3,3,8,3,-1,3;
  2,1,1,3,7,-3,-2;
  2,1,1,-1,-3,3,2;
  0,0,0,3,-2,2,8]

def metric (sw : Bool) : Matrix (Fin 7) (Fin 7) ℤ :=
  if sw then !![
  62,-28,-28,36,-67,-37,-6;
  -28,32,12,-24,28,8,4;
  -28,12,32,-24,28,8,4;
  36,-24,-24,48,-56,-16,-8;
  -67,28,28,-56,132,52,1;
  -37,8,8,-16,52,72,11;
  -6,4,4,-8,1,11,18]
  else !![
  57,-18,-18,16,-47,-67,-1;
  -18,32,12,-24,8,-12,14;
  -18,12,32,-24,8,-12,14;
  16,-24,-24,48,-16,24,-28;
  -47,8,8,-16,72,92,1;
  -67,-12,-12,24,92,212,-39;
  -1,14,14,-28,1,-39,33]

def q00 : Matrix (Fin 7) (Fin 7) ℤ := !![
  -1,-7,1,15,0,3,1;
  0,0,10,0,4,2,0;
  0,0,0,0,-4,-12,0;
  0,0,0,0,0,0,0;
  0,0,0,0,6,18,-2;
  0,0,0,0,0,12,-4;
  0,0,0,0,0,0,0]

def q01 : Matrix (Fin 7) (Fin 7) ℤ := !![
  -1,0,1,1,0,2,0;
  0,0,0,0,0,0,0;
  0,0,0,0,0,-2,0;
  0,0,0,0,-2,-4,0;
  0,0,0,0,2,4,0;
  0,0,0,0,0,0,0;
  0,0,0,0,0,0,0]

def q10 : Matrix (Fin 7) (Fin 7) ℤ := !![
  -4,0,3,5,5,6,4;
  0,0,0,0,0,0,0;
  0,0,0,0,0,-2,-1;
  0,0,0,0,0,2,1;
  0,0,0,0,0,-2,-3;
  0,0,0,0,0,0,-2;
  0,0,0,0,0,0,0]

def q11 : Matrix (Fin 7) (Fin 7) ℤ := !![
  -13,2,2,20,24,24,11;
  0,0,-4,0,0,0,0;
  0,0,4,0,-4,-4,-2;
  0,0,0,0,0,0,0;
  0,0,0,0,0,-48,-22;
  0,0,0,0,0,0,2;
  0,0,0,0,0,0,0]

def q12 : Matrix (Fin 7) (Fin 7) ℤ := !![
  3,0,0,0,-6,-8,-4;
  0,0,0,0,0,0,0;
  0,0,0,0,0,0,0;
  0,0,0,0,0,-4,-2;
  0,0,0,0,0,12,6;
  0,0,0,0,0,4,4;
  0,0,0,0,0,0,1]

abbrev V := Fin 7 → ℤ
abbrev Mat := Matrix (Fin 7) (Fin 7) ℤ

def inner (x y : V) : ℤ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6

def form (Q : Mat) (x : V) : ℤ := inner x (fun i => inner (Q i) x)

def test (sw : Bool) (a b c d e f g : ℤ) : Prop :=
  let x : V := ![a,b,c,d,e,f,g]
  let y := b + c + d + e - a + f
  let z := 2*b + 2*c + 2*d + e - a + g
  let r := 6*a - 6*b - 6*c - 4*e + 8*y + 2*z + if sw then z-e-2*y else 0
  b*e ≤ 1 → (sw = true → e ≤ 1) →
    0 ≤ 4*a - 10*b - 7*c - 11*d - 3*e + 6*y + 3*z →
    0 ≤ y → 0 ≤ z → 0 ≤ r → r % 2 = 0 → form (metric sw) x ≤ 100 →
    if sw then
      0 ≤ form q10 x ∧ (form q10 x ≤ 6 →
      0 ≤ form q11 x ∧ (form q11 x ≤ 40 →
      0 ≤ form q12 x ∧ (form q12 x ≤ 6 → a*d = 0)))
    else 0 ≤ form q00 x ∧ (form q00 x ≤ 19 → 0 ≤ form q01 x)

private instance testDecidable (sw : Bool) (a b c d e f g : ℤ) :
    Decidable (test sw a b c d e f g) := by unfold test; dsimp only; infer_instance

theorem certificate : ∀ (sw : Bool) (a b c d e f : Fin 3) (g : Fin 5),
    test sw a b c d e (f.val - 1) (g.val - 2) := by decide +kernel

end CatLib.MoritaClassification.TwistedGram
