/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:38:15 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Unitarity
public import CatLib.FusionCategory.Pointed.Braided.IsometricAction
public import CatLib.FusionCategory.Unitarity.Equivariantization

/-! # Hilbert presentations for equivariantizations of pointed categories

The input tensor action need not preserve a chosen dagger. First present the
pointed category on graded Hilbert spaces and then lift the action there.
This also applies to the action built from an isometry of a pre-metric group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace PointedFusionCategory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : IsPointedTensorCategory (C := C))
  (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C] [TensorGroupAction ℂ G C]

/-- A unitary presentation of the chosen action's equivariantization. -/
def unitaryEquivariantization : UnitaryModel (EquivariantObject G C) := by
  letI := ofExisting ℂ C p
  exact (unitaryModel C).some.equivariantization G

/-- The comparison retains the forgetful tensor functor. -/
theorem unitaryEquivariantization_forget :
    letI := ofExisting ℂ C p
    (unitaryModel C).some.RealizesForget G (unitaryEquivariantization p G) := by
  let := ofExisting ℂ C p
  exact (unitaryModel C).some.equivariantization_forget G

end PointedFusionCategory

namespace PointedBraiding.IsometricAction
open AbelianThreeCocycle
variable {G : Type*} [Group G] [Fintype G] {H : Type} [CommGroup H] [Fintype H]
    {v : cocycles H ℂˣ} (K : IsometricAction G v)

/-- The tensor category underlying the isometric-action model is unitarizable. -/
def unitaryModel : UnitaryModel K.Model := by
  letI := K.lift.action
  letI := K.lift.tensor
  exact PointedFusionCategory.unitaryEquivariantization (C := RibbonModel v)
    (line_groupOfSimples v).isPointed G

end PointedBraiding.IsometricAction
end CatLib
