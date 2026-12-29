/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:09:23 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Tables
public import CatLib.Classification.OrbitSizes
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite conjugacy tests for the small metric groups

The cyclic forms are transitive under powering. On the Klein group
the two equal-semion rows are exchanged. The opposite-semion row is
fixed but its two generators are interchanged. Keeping the sign
character in this comparison detects the extra two-element orbit.
-/

@[expose] public section
namespace CatLib.LowRankPointed.Shape

variable (s : Shape)
set_option maxHeartbeats 2000000

/-- The common power and the group automorphism act simultaneously. -/
def GaloisMatch (a b : s.Index) : Prop :=
  ∃ j : Fin s.modulus, s.modulus.Coprime j.val ∧ ∃ i : Fin s.autOrder,
    (∀ g, j.val • (s.representative b).q (s.move i g) = (s.representative a).q g) ∧
    ∀ g, (s.representative b).sign (s.move i g) = (s.representative a).sign g

instance (a b : s.Index) : Decidable (s.GaloisMatch a b) := by
  unfold GaloisMatch
  infer_instance

def formOrbitCount : Shape → ℕ
  | .kleinFour => 4
  | _ => 1

def signOrbitCount : Shape → ℕ
  | .kleinFour => 11
  | .cyclicTwo | .cyclicFour => 2
  | _ => 1

instance : NeZero s.formOrbitCount := by cases s <;> constructor <;> decide
instance : NeZero s.signOrbitCount := by cases s <;> constructor <;> decide

/-- The two chiral semion products give the same braided orbit. -/
def formOrbit : (s : Shape) → Fin s.formCount → Fin s.formOrbitCount
  | .kleinFour, i => ![0,1,2,3,2] i
  | .cyclicTwo, _ => 0
  | .cyclicThree, _ => 0
  | .cyclicFour, _ => 0
  | .cyclicFive, _ => 0

/-- The Galois and relabeling invariant of an actual signed row.
For the opposite-semion pair the two one-negative choices are exchanged. -/
def signOrbit : (s : Shape) → s.Index → Fin s.signOrbitCount
  | .cyclicTwo, a => a.2
  | .cyclicFour, a => a.2
  | .cyclicThree, _ => 0
  | .cyclicFive, _ => 0
  | .kleinFour, a =>
    let j := a.2.val
    match a.1.val with
    | 0 => Fin.ofNat 11 j
    | 1 => Fin.ofNat 11 (3 + j)
    | 3 => if j = 0 then 8 else if j = 3 then 10 else 9
    | _ => Fin.ofNat 11 (5 + j)

theorem formOrbit_iff : ∀ a b : Fin s.formCount,
    s.GaloisMatch ⟨a,0⟩ ⟨b,0⟩ ↔ s.formOrbit a = s.formOrbit b := by
  cases s <;> decide +kernel

theorem signOrbit_iff : ∀ a b, s.GaloisMatch a b ↔ s.signOrbit a = s.signOrbit b := by
  cases s <;> decide +kernel

theorem formOrbit_surjective : Function.Surjective s.formOrbit := by
  unfold Function.Surjective
  cases s <;> decide +kernel

theorem signOrbit_surjective : Function.Surjective s.signOrbit := by
  unfold Function.Surjective
  cases s <;> decide +kernel

def formOrbitSizes : Shape → Multiset ℕ
  | .cyclicFour => {4}
  | .kleinFour => {1,1,2,1}
  | _ => {2}

def signOrbitSizes : Shape → Multiset ℕ
  | .cyclicTwo => {2,2}
  | .cyclicFour => {4,4}
  | .kleinFour => {1,1,1,1,1,2,2,2,1,2,1}
  | _ => {2}

theorem formOrbit_sizes :
    OrbitSizes (fun a b => s.GaloisMatch ⟨a,0⟩ ⟨b,0⟩) s.formOrbitSizes := by
  apply Eq.mp (congrArg (OrbitSizes _) ?_) (OrbitSizes.of_key s.formOrbit s.formOrbit_surjective s.formOrbit_iff)
  simp only [Nat.card_eq_fintype_card]
  cases s <;> decide +kernel

theorem signOrbit_sizes : OrbitSizes s.GaloisMatch s.signOrbitSizes := by
  apply Eq.mp (congrArg (OrbitSizes _) ?_) (OrbitSizes.of_key s.signOrbit s.signOrbit_surjective s.signOrbit_iff)
  simp only [Nat.card_eq_fintype_card]
  cases s <;> decide +kernel

end CatLib.LowRankPointed.Shape
