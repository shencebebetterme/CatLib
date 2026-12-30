/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:44:52 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Condensation
public import CatLib.FusionCategory.Unitarity.LocalDagger
public import CatLib.Models.GradedHilbert.BraidedTransport

/-! # Unitarizability under connected étale condensation

The initial datum is a Hilbert model of the tensor category. Pull the
given braiding back to that model and normalize the transported algebra.
All right modules acquire a Hilbert model, and the local modules inherit
one along the full tensor inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (u : Nonempty (UnitaryModel C))
include h u

/-- Unitarizability of the entire category of right modules. -/
theorem RightModules.unitaryModel :
    letI := h.1.1
    Nonempty (UnitaryModel (RightModules A)) := by
  let := h.1.1
  obtain ⟨V⟩ := u
  let := V.braiding
  let E := V.braidedComparison.symm
  obtain ⟨D,c,U,e⟩ := QuantumSchur.unitary_modules_of_equivalence E.equiv.functor A h
  exact UnitaryModel.of_tensor_equivalence e

/-- Unitarizability of the local modules, without nondegeneracy of the ambient braiding. -/
theorem LocalModules.unitaryModel :
    letI := h.1.1
    Nonempty (UnitaryModel (LocalModules A)) := by
  let := h.1.1
  exact unitaryModel_of_rightModules h (RightModules.unitaryModel h u)

end CatLib
