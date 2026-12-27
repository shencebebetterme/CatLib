/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:26:34 +08:00
-/
module

public import CatLib.ModularFunctor.VacuumTorus
public import CatLib.ModularFunctor.HandleMeridian

/-! # The coevaluation basis of the handle block
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k
local notation "E" => Fintype.equivFin L

/-- The generator chosen by the tensor adjunction is the actual cup. -/
theorem handleChannelLine_one (j : Fin (Fintype.card L)) :
    handleChannelLine k j 1 = handleCoevaluation k j := by
  simp [handleChannelLine,handleCoevaluation,Linear.homCongr,
    tensorLeftHomLinearEquiv,tensorLeftHomEquiv]
  monoidal

/-- Simple-channel coordinates of an arbitrary torus state. -/
theorem vacuumTorusCoordinates_apply (x : V) (i : L) :
    vacuumTorusCoordinates k x i =
      (handleChannelLine k (E i)).symm (x ≫ biproduct.π (handleSummand k) (E i)) := rfl

/-- The simple coevaluations give the basis of the one-handle block. -/
def handleBasis : Module.Basis L k (V) :=
  (Pi.basisFun k L).map (vacuumTorusCoordinates k).symm

theorem vacuumTorusCoordinates_basis (i : L) :
    vacuumTorusCoordinates k (handleBasis k i) = Pi.single i 1 := by
  rw [handleBasis,Module.Basis.map_apply,Pi.basisFun_apply,LinearEquiv.apply_symm_apply]

theorem handleBasis_apply (i : L) :
    handleBasis k i = handleCoevaluation k (E i) ≫ biproduct.ι (handleSummand k) (E i) := by
  apply (vacuumTorusCoordinates k).injective
  rw [vacuumTorusCoordinates_basis]
  funext j
  rw [vacuumTorusCoordinates_apply]
  by_cases h : i = j
  · subst j
    rw [Category.assoc,biproduct.ι_π_self,Category.comp_id,← handleChannelLine_one]
    simp
  · have he := (E).injective.ne h
    simp [he,Ne.symm h]

theorem handleBasis_vacuum :
    handleBasis k (fusionUnitClass (C := C) k) = handleVacuum k :=
  handleBasis_apply _ _

variable [BraidedCategory C] (r : RibbonStructure C)

/-- A meridian twist acts diagonally in these coordinates. -/
theorem handleBasis_meridian (i : L) :
    handleBasis k i ≫ (handleMeridian k r).asIso.hom = twistScalar k r i • handleBasis k i := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc,handleMeridian_channel,Linear.comp_smul,Linear.smul_comp,handleBasis_apply]
  by_cases h : E i = j
  · subst j
    rw [Equiv.symm_apply_apply]
  · simp [h]

end CatLib.ModularFunctor
