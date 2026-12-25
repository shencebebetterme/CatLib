/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Lifting conjugations to bialgebra automorphisms -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open ModuleObjects.Diagonal.Bar.Outer

example (a : Hˣ) :
    a ∈ lifts k H ↔ ∀ b, Commute (Coalgebra.comul (R := k) b) (defect k a).val := mem_lifts a

example : (project k H).range = (out k H).ker := project_range k H

#print axioms ModuleObjects.Diagonal.Bar.Outer.bialgebraAut
#print axioms ModuleObjects.Diagonal.Bar.Outer.inner
#print axioms ModuleObjects.Diagonal.Bar.Outer.biInner
#print axioms ModuleObjects.Diagonal.Bar.Outer.biInner_normal
#print axioms ModuleObjects.Diagonal.Bar.Outer.AlgebraOuter
#print axioms ModuleObjects.Diagonal.Bar.Outer.BialgebraOuter
#print axioms ModuleObjects.Diagonal.Bar.Outer.out
#print axioms ModuleObjects.Diagonal.Bar.Outer.lifts
#print axioms ModuleObjects.Diagonal.Bar.Outer.project
#print axioms ModuleObjects.Diagonal.Bar.Outer.project_range
#print axioms ModuleObjects.Diagonal.Bar.Outer.defect
#print axioms ModuleObjects.Diagonal.Bar.Outer.mem_lifts
#print axioms ModuleObjects.Diagonal.Bar.Outer.defect_invariant
#print axioms ModuleObjects.Diagonal.Bar.Outer.defect_mul
#print axioms ModuleObjects.Diagonal.Bar.Outer.defect_eq
#print axioms ModuleObjects.Diagonal.Bar.Outer.project_eq_one
