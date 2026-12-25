/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:42:06 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The tensor nerve on ordinary powers -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open TensorNerve Cosimplicial Simplicial
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

example (n : ℕ) : (Fin n → C) ≌ Strings C n := tuples C n

example (a b : Aut (power F 2)) (e : Cycle (powerGroup F) a)
    (g : Gauge (powerGroup F) a b) : Cycle (powerGroup F) b :=
  gauge_two (group_one_commutative F) e g

example (a b : Aut (power (𝟭 C) 3)) (e : Cycle (powerGroup (𝟭 C)) a)
    (g : Gauge (powerGroup (𝟭 C)) a b) : Cycle (powerGroup (𝟭 C)) b :=
  gauge_three (group_two_commutative C) e g

example (k : Type*) [CommRing k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] : GroupCommutativeTo 1 (units (powerAlgebra F k)) :=
  CommutativeTo.units (one_commutative F k)

#print axioms TensorNerve.Diagram
#print axioms TensorNerve.Diagram.restrict_comp
#print axioms TensorNerve.Diagram.image_restrict
#print axioms TensorNerve.Diagram.extend
#print axioms TensorNerve.Diagram.extend_natural
#print axioms TensorNerve.Diagram.extend_extend
#print axioms TensorNerve.Diagram.adjacent
#print axioms TensorNerve.act
#print axioms TensorNerve.act_comp
#print axioms TensorNerve.actAlg
#print axioms TensorNerve.automorphisms
#print axioms TensorNerve.endomorphisms
#print axioms TensorNerve.coface_apply
#print axioms TensorNerve.codegeneracy_apply
#print axioms TensorNerve.cons
#print axioms TensorNerve.join
#print axioms TensorNerve.step
#print axioms TensorNerve.tuples
#print axioms TensorNerve.power
#print axioms TensorNerve.power_three
#print axioms TensorNerve.powerIso
#print axioms TensorNerve.powerGroup
#print axioms TensorNerve.powerAlgebra
#print axioms TensorNerve.endPower
#print axioms TensorNerve.autPower
#print axioms TensorNerve.powerGroup_toEnd
#print axioms TensorNerve.blocks_entry
#print axioms TensorNerve.powerAlgebra_apply
#print axioms TensorNerve.act_commute
#print axioms TensorNerve.Gap.hom
#print axioms TensorNerve.act_gap_commute
#print axioms TensorNerve.act_one
#print axioms TensorNerve.act_two
#print axioms TensorNerve.one_commutative
#print axioms TensorNerve.two_commutative
#print axioms TensorNerve.group_one_commutative
#print axioms TensorNerve.group_two_commutative
