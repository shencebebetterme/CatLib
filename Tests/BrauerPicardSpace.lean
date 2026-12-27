/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:36:14 +08:00
-/
import CatLib.FusionCategory.Morita.BrauerPicardSpace
import CatLib.FusionCategory.Morita.BrauerPicardCenter
import CatLib.FusionCategory.Grading.DiagramExtension
import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange
import CatLib.AlgebraicTopology.CategoricalGroup.Cylinder

/-! # The pointed Brauer–Picard space through its public interface -/

open CategoryTheory CatLib CatLib.BrauerPicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

local notation "B" => space k C

section
attribute [local instance] FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

example : Nonempty (HomotopyGroup.Pi 1 (B).right (B).pt ≃* Skeleton (BraidedAut k (Center C))) :=
  (fundamentalGroup k C).map fun e => e.trans (Skeleton.mulEquiv (centerEquivalence k C))
end

example : Nonempty (HomotopyGroup.Pi 2 (B).right (B).pt ≃* (Skeleton (Center C))ˣ) := second k C
example : Nonempty (HomotopyGroup.Pi 3 (B).right (B).pt ≃* kˣ) := third k C
example (n : ℕ) (h : 4 ≤ n) : Subsingleton (HomotopyGroup.Pi n (B).right (B).pt) :=
  higher k C n h

#print axioms BrauerPicard.kanComplex
#print axioms BrauerPicard.pathConnected
#print axioms BrauerPicard.fundamentalGroup
#print axioms BrauerPicard.second
#print axioms BrauerPicard.third
#print axioms BrauerPicard.higher

-- The neutral module is fixed here. The multiplication is allowed to vary.
example (G : Type u) [Group G] :
    FusionGrading.FixedExtension k G C ≃ RegularDiagram k G C :=
  FusionGrading.FixedExtension.diagramEquiv k G C

#print axioms FusionGrading.FixedExtension.diagramEquiv
#print axioms BrauerPicard.Comparison.pull
#print axioms CategoricalGroup.Pentagon.Diagram.equiv
#print axioms CategoricalGroup.Pentagon.Diagram.exists_homotopy_iff
