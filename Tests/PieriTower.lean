/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:06:03 +08:00
-/
module

import CatLib.Models.SlTwo.PieriTower
import CatLib.Models.SlTwo.QuantumRigidity
import CatLib.FusionCategory.FusionChannels.PowerRecognition

/-! # Recognition on the alcove tower without a choice of recoupling data -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.QuantumSL2 CatLib.SlTwo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : ℕ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (k+2)) (pos : 0 < k)

example :
    letI := Weyl.tensorStable h
    letI S := Weyl.fusionCategory h pos
    letI : RigidCategory (Tilting.Quotient q) := S.rigid
    let V := (Tilting.project q).obj (Tilting.standard q)
    Simple V ∧ IsTensorGenerator V ∧ fusionFPDim ℂ V = 2 * Real.cos (Real.pi / (k+2 : ℕ)) := by
  let := Weyl.tensorStable h
  let S := Weyl.fusionCategory h pos
  let : RigidCategory (Tilting.Quotient q) := S.rigid
  let r := Weyl.pieri h pos
  exact ⟨r.simple, r.generator, r.dim⟩

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] {F : C ⥤ D} [F.Additive] [F.Linear ℂ]
    {X : C} {Y : D} [ExactPairing X X] [ExactPairing Y Y]
    {P : TensorLink F X Y} {d : SchurGenerators ℂ (Weight k) C}

example (r : Pieri d X pos) (t : P.Dual) (u : 𝟙_ D ≅ F.obj (𝟙_ C)) :
    Nonempty F.Monoidal := by
  let := r.simple
  exact t.monoidal_of_levels u r.oneNew r.apart r.cover

#print axioms Pieri.oneNew
#print axioms Pieri.apart
#print axioms Pieri.cover
