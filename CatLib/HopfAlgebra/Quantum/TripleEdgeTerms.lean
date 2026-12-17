/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:30:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTerms

/-! # Generic expressions for the length-five triple-edge transfer -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι) (s : Half)
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)

/-- A twice-reflected divided power at the adjacent node, first by `i`, then by `j`. -/
def twiceOff (j : ι) (n : ℕ) : U G :=
  let z := n * D.mult i j
  let r : Frac := match s with | .pos => -weight q (-1) | .neg => 1
  r^z • ∑ b ∈ range (z+1), (-weight q 1)^b •
    (reflectedOff D j s i (z-b) * reflectedSelf D j s n * reflectedOff D j s i b)

/-- A twice-reflected divided power at the initial node. -/
def twiceSelf (j : ι) (n : ℕ) : U G :=
  match s with
  | .pos => (-weight q (1+n))^n •
      (reflectedOff D j .neg i n * (Kinv G i * Kinv G j ^ D.mult j i) ^ n)
  | .neg => (-weight q (-1+n))^n •
      (reflectedOff D j .pos i n * (K G i * K G j ^ D.mult j i) ^ n)

/-- Inverse reflection of a divided power at an adjacent node. -/
def reverseOff (j : ι) (n : ℕ) : U G :=
  let z := n * D.mult i j
  let r : Frac := match s with | .pos => -weight q (-1) | .neg => 1
  r^z • ∑ b ∈ range (z+1), (-weight q 1)^b •
    (divided D s i b * divided D s j n * divided D s i (z-b))

/-- Inverse reflection of a divided power at the reflecting node. -/
def reverseSelf (n : ℕ) : U G :=
  match s with
  | .pos => (-weight q (1+n))^n • (K G i ^ n * divided D .neg i n)
  | .neg => (-weight q (-1+n))^n • (Kinv G i ^ n * divided D .pos i n)

/-- The middle equality comparing three forward to two inverse reflections. -/
def tripleEdgeIdentity (D : Datum k ι) (s : Half) (i j : ι) (n : ℕ) : Prop :=
  let z := n * D.mult j i
  (∑ b ∈ range (z+1), (-weight ((generic D).param j) 1)^b •
    (twiceOff D i s j (z-b) * twiceSelf D i s j n * twiceOff D i s j b)) =
    ∑ b ∈ range (z+1), (-weight ((generic D).param j) 1)^b •
      (reverseOff D i s j b * reverseSelf D i s n * reverseOff D i s j (z-b))

end CatLib.QuantumGroup.Lusztig
