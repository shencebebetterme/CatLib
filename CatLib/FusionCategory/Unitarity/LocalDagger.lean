/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:38:09 +08:00
-/
module

public import CatLib.FusionCategory.UnitaryCondensation
public import CatLib.FusionCategory.Unitarity.Embedding
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # Unitary models of local modules over normalized Q-systems

The comparison of local dagger modules with all local modules uses
the descended braiding. More generally unitarizability of the full
module category implies that of its local subcategory.

The dagger module comparison is adapted from
`CatLib.FusionCategory.Fermionic.UnitaryExtension`,
copyright 2026 Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert TensorCategory
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {D : Type*} [Category* D] [UFC D] [BraidedCategory D] {B : D} [MonObj B]

/-- Forget the dagger condition on local modules, retaining the braiding. -/
def IsNormalizedQSystem.localBraidedEquivalence (q : IsNormalizedQSystem B)
    (h : IsConnectedEtaleAlgebraObject ℂ B) :
    letI := h.1.1
    letI := q.localUnitaryFusion Unitary.automatic_braiding h.2
    LinearBraidedEquivalence ℂ q.localDaggerModules.FullSubcategory (LocalModules B) := by
  let := h.1.1
  let := q.localUnitaryFusion Unitary.automatic_braiding h.2
  exact {
    equiv := q.localDaggerEquivalence
    braided := q.localEquivalenceBraided
    additive := {map_add := by intros; rfl}
    linear := {map_smul := by intros; rfl} }

namespace LocalModules

theorem unitaryModel_of_normalized (h : IsConnectedEtaleAlgebraObject ℂ B)
    (q : IsNormalizedQSystem B) :
    letI := h.1.1
    Nonempty (UnitaryModel (LocalModules B)) := by
  let := h.1.1
  let := q.localUnitaryFusion Unitary.automatic_braiding h.2
  exact UnitaryModel.of_tensor_equivalence
    ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨q.localBraidedEquivalence h⟩).isTensorEquivalent

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {A : C} [MonObj A]

/-- The local modules form a full fusion subcategory. No unitary
structure is required on the ambient category. -/
theorem unitaryModel_of_rightModules [IsCommMonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (u : Nonempty (UnitaryModel (RightModules A))) :
    Nonempty (UnitaryModel (LocalModules A)) := by
  let := RightModules.fusion ℂ A h
  let := RightModules.rigid ℂ A h.1.2
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  exact UnitaryModel.of_embedding (IsLocalModule A).ι (IsLocalModule A).fullyFaithfulι u

end LocalModules
end CatLib
