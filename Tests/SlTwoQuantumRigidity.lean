/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:39:53 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumRigidity

/-! # The fusion structure uses the original divided-power tensor product -/

noncomputable section
open CatLib CategoryTheory CatLib.QuantumSL2

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ}
    (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2)) (pos : 0 < ℓ)
local notation "Q" => Tilting.Quotient q

example (a : SlTwo.Weight ℓ) :
    letI := Weyl.tensorStable h
    Nonempty (Retract (Weyl.simpleObject h a)
      (tensorPowerObject ((Tilting.project q).obj (Tilting.standard q)) a.val)) := by
  let := Weyl.tensorStable h
  exact (Weyl.pieri h pos).retract_power a

example :
    letI := Weyl.tensorStable h
    let F := Weyl.fusionCategory h pos
    F.abelian = (Weyl.generators h).additiveAbelian ∧
      F.monoidal = (inferInstance : MonoidalCategory (Q)) ∧
      F.linear = (inferInstance : Linear k (Q)) := by
  refine ⟨?_,?_,?_⟩ <;> with_reducible_and_instances rfl

example :
    letI := Weyl.tensorStable h
    letI F := Weyl.fusionCategory h pos
    letI : RigidCategory (Q) := F.rigid
    IsFusionCategory k (Q) ∧ Nonempty (Tilting.project q).Monoidal := by
  let := Weyl.tensorStable h
  let F := Weyl.fusionCategory h pos
  let : RigidCategory (Q) := F.rigid
  exact ⟨inferInstance,⟨inferInstance⟩⟩

#print axioms Weyl.fusionCategory
