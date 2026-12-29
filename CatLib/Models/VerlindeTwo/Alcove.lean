/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:31:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Antipode
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import CatLib.HopfAlgebra.Quantum.SL2.WeylRelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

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

open CatLib.QuantumSL2 QuantumGroup

theorem parameter_ne_inv : (parameter hq : k) ≠ (parameter hq : k)⁻¹ := by
  change q ≠ q⁻¹
  intro e
  apply hq.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
  rw [sq, ← mul_inv_cancel₀ (hq.ne_zero (by decide))]
  exact congrArg (q * ·) e

theorem quantumInteger_two : quantumInteger k (parameter hq) 2 = q - q^3 := by
  change quantumInteger k (parameter hq) (1 + 1) = _
  rw [quantumInteger_add, Weyl.integer_one _ (parameter_ne_inv hq), weight_eq, weight_eq,
    show (parameter hq : k) = q by rfl, zpow_one, zpow_neg_one, inverse hq]
  ring

/-- The three explicit matrices use the divided-power basis of the Weyl modules. -/
theorem action_eq_weyl (a : Weight) :
    action q a = Weyl.act (parameter hq) (highest a) := by
  have hinv : (q ^ 2)⁻¹ = -q ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    have := fourth hq
    grind
  have h1 := Weyl.integer_one _ (parameter_ne_inv hq)
  have h2 := quantumInteger_two hq
  have hp : (parameter hq : k) = q := rfl
  funext g
  cases g <;> cases a <;> ext i j <;>
    simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [action, Weyl.act, Weyl.wt, torus, highest, diagonal_apply, weight_eq, hp,
      h1, h2, zpow_neg, inverse hq, hinv]

include hq in
theorem denominator : (q - q⁻¹)⁻¹ = -(q+q^3)/2 := by
  have ht : (2 : k) ≠ 0 := by
    intro h
    apply hq.pow_ne_one_of_pos_of_lt (show 4 ≠ 0 by decide) (by decide)
    rw [fourth hq, neg_eq_iff_add_eq_zero, one_add_one_eq_two, h]
  rw [inverse hq]
  apply inv_eq_of_mul_eq_one_right
  have h := fourth hq
  field_simp
  grind

theorem relations (a : Weight) : QuantumSL2.Relations (parameter hq) (action q a) := by
  rw [action_eq_weyl hq]
  exact Weyl.relations _ _

/-- The three actual representations of the Drinfeld–Jimbo algebra. -/
def representation (a : Weight) :
    QuantumSL2 (parameter hq) →ₐ[k] Matrix (BasisIndex a) (BasisIndex a) k :=
  QuantumSL2.lift _ _ (relations hq a)

@[simp] theorem representation_gen (a : Weight) (g : QuantumSL2Generator) :
    representation hq a (QuantumSL2.gen (parameter hq) g) = action q a g :=
  QuantumSL2.lift_gen _ _ _ g

variable (q)

/-- The tensor actions obtained by applying the coproduct to the four generators. -/
abbrev pairAction (a b : Weight) : QuantumSL2.Operators k (BasisIndex a × BasisIndex b) :=
  QuantumSL2.tensor (action q a) (action q b)

theorem action_K_torus (a : Weight) :
    action q a K = diagonal (fun i => torus q a i.val) := by
  ext i j
  simp [action, diagonal_apply]

theorem pairAction_K_torus (a b : Weight) :
    pairAction q a b K = diagonal (fun p => torus q a p.1.val * torus q b p.2.val) := by
  rw [pairAction, QuantumSL2.tensor, action_K_torus, action_K_torus, diagonal_kronecker_diagonal]

end CatLib.VerlindeTwo
