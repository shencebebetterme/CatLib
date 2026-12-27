/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:27:44 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBasis
public import CatLib.Modular.FusionOperators

/-! # Encircling a handle in its simple channels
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

variable [BraidedCategory C] (r : RibbonStructure C)
local notation "d" => ribbonSimpleDimensionOver k r
local notation "S" => r.sMatrix k

/-- Close the probe around the first strand of each dual pair. -/
def handleEncircling (a : L) : handleObject (C := C) k ⟶ handleObject k :=
  biproduct.map (f := handleSummand k) (g := handleSummand k) fun j =>
    let i := (E).symm j
    pivotalPartialRight r.toBraidingTwist.toPivotal
      (doubleBraiding i.rep a.rep).hom ▷ (fusionDualClass k i).rep

theorem handleEncircling_channel (a : L) (j : Fin (Fintype.card L)) :
    handleEncircling k r a ≫ biproduct.π (handleSummand k) j =
      (S ((E).symm j) a / d ((E).symm j)) • biproduct.π (handleSummand k) j := by
  rw [handleEncircling,biproduct.map_π]
  simp only [simple_encircling,MonoidalLinear.smul_whiskerRight,
    id_whiskerRight,Linear.comp_smul]
  erw [Category.comp_id]

/-- All probes are simultaneously diagonal on the coevaluation basis. -/
theorem handleBasis_encircling (i a : L) :
    handleBasis k i ≫ handleEncircling k r a = (S i a / d i) • handleBasis k i := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc,handleEncircling_channel,Linear.comp_smul,Linear.smul_comp,handleBasis_apply]
  by_cases h : E i = j
  · subst j
    rw [Equiv.symm_apply_apply]
  · simp [h]

/-- Coordinate form of the actual categorical encircling action. -/
theorem vacuumTorusCoordinates_encircling (x : V) (a : L) :
    vacuumTorusCoordinates k (x ≫ handleEncircling k r a) =
      Matrix.toLin' (hopfDiagonal k r a) (vacuumTorusCoordinates k x) := by
  funext i
  rw [Matrix.toLin'_apply,hopfDiagonal,Matrix.mulVec_diagonal]
  rw [vacuumTorusCoordinates_apply,Category.assoc,handleEncircling_channel,
    Linear.comp_smul,map_smul,Equiv.symm_apply_apply,smul_eq_mul]
  rfl

end CatLib.ModularFunctor
