/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:56:58 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # An infinite family of independent classes identified by full gauges -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
open ModuleObjects.Diagonal.Bar.Residual
variable (k : Type u) [CommRing k]

example : LinearIndependent k (Residual.family k) := independent k

example (n : ℕ) : toFull k (Residual.Free k) (Residual.family k n) =
    toFull k (Residual.Free k) (Residual.family k 0) := same_point k n

example [Nontrivial k] : ¬ Function.Injective (toFull k (Residual.Free k)) :=
  Residual.counterexample k

#print axioms ModuleObjects.Diagonal.Bar.Residual.Free
#print axioms ModuleObjects.Diagonal.Bar.Residual.evaluate
#print axioms ModuleObjects.Diagonal.Bar.Residual.hom_ext
#print axioms ModuleObjects.Diagonal.Bar.Residual.coproduct
#print axioms ModuleObjects.Diagonal.Bar.Residual.groupLike_g
#print axioms ModuleObjects.Diagonal.Bar.Residual.primitive_x
#print axioms ModuleObjects.Diagonal.Bar.Residual.read_letters
#print axioms ModuleObjects.Diagonal.Bar.Residual.letters_injective
#print axioms ModuleObjects.Diagonal.Bar.Residual.coefficient_word
#print axioms ModuleObjects.Diagonal.Bar.Residual.orbit
#print axioms ModuleObjects.Diagonal.Bar.Residual.orbit_val
#print axioms ModuleObjects.Diagonal.Bar.Residual.detect_alternation
#print axioms ModuleObjects.Diagonal.Bar.Residual.family
#print axioms ModuleObjects.Diagonal.Bar.Residual.coordinate_family
#print axioms ModuleObjects.Diagonal.Bar.Residual.independent
#print axioms ModuleObjects.Diagonal.Bar.Residual.same_point
#print axioms ModuleObjects.Diagonal.Bar.Residual.different
#print axioms ModuleObjects.Diagonal.Bar.Residual.counterexample
#print axioms ModuleObjects.Diagonal.Bar.Residual.no_addition
