/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:35:46 +08:00
-/
import integrations.gln.CenterBraids
import integrations.gln.OrderedWeights
import CatLib.FusionCategory.Frobenius.WeightedDiskGeometry
import Lean.Util.CollectAxioms

/-! # Frobenius divisibility

The arithmetic action gives simultaneous primitives for the diagonal
coefficient systems. This supplies the five periods and detection used
by the proof of Proposition 4.1 directly on those systems.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open CategoryTheory FusionCenter Growth
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem ordered_weights : Growth.OrderedWeights := Bands.weighted_ordered

section
open Sphere
variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) {n : ℕ}
    (w : Fin n → SimpleClass M)

/-- Joint detection on the actual diagonal coefficient system. -/
theorem disk_detection (hn : 0 < n) : DiskDetection M r w :=
  Association.detection M r w Tripod.weighted_pentagons
    (ordered_weights _ n (ribbonTwistLevel_pos r) hn)

/-- One normalization gives both the reversal law and all five cuts. -/
theorem five_periods (hn : 0 < n) :
    Disk.FivePeriods (Fintype.equivFin (SimpleClass M)).symm (onDiagonal M r w) :=
  Association.five M r w Tripod.weighted_pentagons
    (ordered_weights _ n (ribbonTwistLevel_pos r) hn)

end

theorem disk_rigidity : Palcoux.DiskRigidity :=
  Growth.disk_rigidity Tripod.weighted_pentagons ordered_weights

theorem proposition41 : Palcoux.Proposition41 :=
  Palcoux.proposition41_of_disks configuration_integrality disk_rigidity

/-- Theorem 1.1 of Burciu, Palcoux and Shen, in the standard universes. -/
theorem theorem11 : Palcoux.Theorem11 :=
  fun C _ _ => Palcoux.divisibility_of_proposition41 proposition41 C

/-- The same statement for arbitrary object and morphism universes. -/
theorem divisibility (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  Palcoux.divisibility_of_proposition41 proposition41 C

open Palcoux in
theorem theorem11_intrinsic {C : Type*} [Category* C] [FusionCategory ℂ C]
    (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C ^ 2 / squaredNorm ℂ X) ∧
    IsIntegral ℤ (TensorCategory.globalDim ℂ C / (positiveNorm X : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (TensorCategory.globalDim ℂ C / pivotalDimension ℂ p X) :=
  (intrinsic_iff.mpr (Gln.divisibility C)) X

open Lean in
run_cmd do
  for name in [``ordered_weights, ``disk_detection, ``five_periods, ``Gln.disk_rigidity,
      ``proposition41, ``theorem11, ``Gln.divisibility, ``theorem11_intrinsic] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
