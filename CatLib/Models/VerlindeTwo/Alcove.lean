/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:31:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Antipode
public import CatLib.Models.TambaraYamagami.IsingParameter
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases

/-! # Alcove modules for quantum sl₂ at level two

We use the divided-power weight bases of the Weyl modules of highest
weights 0, 1 and 2. The parameter satisfies q⁴ = −1. In particular
the quantum integer [2] is q − q³. The coproduct convention is EGNO
5.6.2, with E acting by E ⊗ K + 1 ⊗ E.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Weights below the affine wall at 3. -/
inductive Weight
  | vacuum
  | spin
  | vector
  deriving DecidableEq, Fintype

open Weight

def highest : Weight → ℕ
  | vacuum => 0
  | spin => 1
  | vector => 2

abbrev BasisIndex (a : Weight) := Fin (highest a + 1)

variable {k : Type} [Field k] (q : k)

/-- The eigenvalue of K on the weight j vector, with the basis ordered
from highest to lowest. -/
def torus : Weight → ℕ → k
  | vacuum, _ => 1
  | spin, 0 => q
  | spin, _ => -q^3
  | vector, 0 => q^2
  | vector, 1 => 1
  | vector, _ => -q^2

def action (a : Weight) (g : QuantumSL2Generator) :
    Matrix (BasisIndex a) (BasisIndex a) k :=
  Matrix.of fun i j =>
    match g with
    | E => if i.val+1 = j.val then (if highest a = j.val then 1 else q-q^3) else 0
    | F => if j.val+1 = i.val then (if i.val = 1 then 1 else q-q^3) else 0
    | K => if i = j then torus q a i.val else 0
    | Kinv => if i = j then torus q a (highest a - i.val) else 0

variable {q} (hq : IsPrimitiveRoot q 8)

def parameter : kˣ := Units.mk0 q (hq.ne_zero (by decide))

include hq in
theorem fourth : q ^ 4 = -1 := by
  apply (sq_eq_one_iff.mp ?_).resolve_left (hq.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  rw [← pow_mul]
  exact hq.pow_eq_one

include hq in
theorem inverse : q⁻¹ = -q^3 := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg,← pow_succ',fourth hq,neg_neg]

variable [CharZero k]

include hq in
theorem denominator : (q - q⁻¹)⁻¹ = -(q+q^3)/2 := by
  rw [inverse hq]
  apply inv_eq_of_mul_eq_one_right
  have h := fourth hq
  grind

theorem relations (a : Weight) : QuantumSL2.Relations (parameter hq) (action q a) := by
  have h := fourth hq
  have hp : (parameter hq : k) = q := rfl
  constructor <;> try simp only [hp, denominator hq]
  all_goals
    cases a <;> ext i j <;>
      simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, BasisIndex, highest, Fin.sum_univ_succ, action, torus,
        inverse hq] <;> grind

/-- The three actual representations of the Drinfeld–Jimbo algebra. -/
def representation (a : Weight) :
    QuantumSL2 (parameter hq) →ₐ[k] Matrix (BasisIndex a) (BasisIndex a) k :=
  QuantumSL2.lift _ _ (relations hq a)

@[simp] theorem representation_gen (a : Weight) (g : QuantumSL2Generator) :
    representation hq a (QuantumSL2.gen (parameter hq) g) = action q a g :=
  QuantumSL2.lift_gen _ _ _ g

variable (q)

/-- The tensor actions obtained by applying the coproduct to the four generators. -/
def pairAction (a b : Weight) (g : QuantumSL2Generator) :
    Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k :=
  match g with
  | E => action q a E ⊗ₖ action q b K + (1 : Matrix (BasisIndex a) _ k) ⊗ₖ action q b E
  | F => action q a F ⊗ₖ (1 : Matrix (BasisIndex b) _ k) + action q a Kinv ⊗ₖ action q b F
  | K => action q a K ⊗ₖ action q b K
  | Kinv => action q a Kinv ⊗ₖ action q b Kinv

end CatLib.VerlindeTwo
