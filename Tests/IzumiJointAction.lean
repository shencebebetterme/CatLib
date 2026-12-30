/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:21:44 +08:00
-/
module

import CatLib.Classification.RankFour.IzumiXu.JointAction
import CatLib.NumberTheory.QuadraticAutomorphism

/-! # Joint Galois orbits of the two rank-four near-group rows -/

open CatLib.IzumiXu CatLib.IzumiXu.Classification

example (x y : Pair) :
    (∃ σ, jointAction σ x = y) ↔ relativePhase x = relativePhase y :=
  joint_iff x y

example (x : Pair) : Nat.card {y // jointOrbit.r x y} = 8 := joint_orbit_size x
example : Nat.card (Quotient jointOrbit) = 2 := joint_orbit_count
example : Nat.card (Set.range jointAction) = 8 := joint_image_card

#print axioms CatLib.exists_aut_of_nonsquare
#print axioms CatLib.IzumiXu.Galois.exists_move
#print axioms CatLib.IzumiXu.Galois.simultaneous
#print axioms CatLib.IzumiXu.Classification.joint_iff
#print axioms CatLib.IzumiXu.Classification.joint_image_card
#print axioms CatLib.IzumiXu.Classification.joint_orbit_count
#print axioms CatLib.IzumiXu.Classification.joint_orbit_size
