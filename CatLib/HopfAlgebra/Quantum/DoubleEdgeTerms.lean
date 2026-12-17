/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:20:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower

/-! # Generic divided powers after reflection -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)

/-- Reflection of a divided power at the reflecting node. -/
def reflectedSelf (s : Half) (n : ℕ) : U G :=
  match s with
  | .pos => (-weight q (1+n))^n • (divided D .neg i n * Kinv G i ^ n)
  | .neg => (-weight q (-1+n))^n • (divided D .pos i n * K G i ^ n)

/-- Reflection of a divided power at an adjacent node. -/
def reflectedOff (s : Half) (j : ι) (n : ℕ) : U G :=
  let z := n * D.mult i j
  let r : Frac := match s with | .pos => -weight q (-1) | .neg => 1
  r^z • ∑ b ∈ range (z+1), (-weight q 1)^b •
    (divided D s i (z-b) * divided D s j n * divided D s i b)

/-- The generic transfer identity with the outer reflection removed. -/
def doubleEdgeIdentity (D : Datum k ι) (s : Half) (i j : ι) (n : ℕ) : Prop :=
  let z := n * D.mult j i
  (∑ b ∈ range (z+1), (-weight ((generic D).param j) 1)^b •
    (reflectedOff D i s j (z-b) * reflectedSelf D i s n * reflectedOff D i s j b)) =
    ∑ b ∈ range (z+1), (-weight ((generic D).param j) 1)^b •
      (divided D s j b * divided D s i n * divided D s j (z-b))

end CatLib.QuantumGroup.Lusztig
