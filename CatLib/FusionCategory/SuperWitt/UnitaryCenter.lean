/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:31:59 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.UnitaryCondensation
public import CatLib.FusionCategory.Witt.UnitaryCenter
public import CatLib.FusionCategory.Fermionic.Descent

/-! # Relative centers of unitary fusion categories

The centralizer of the specified copy of super vector spaces in a
Drinfeld center detects both pseudo-unitarity and unitarizability of
the base. A unitarizable super-Witt trivial category therefore admits
a presentation as a relative center on a unitary base.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory GradedHilbert TensorCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {B : Type 1} [Category.{0} B] [FusionCategory ℂ B]

theorem Over.pseudoUnitary_iff (T : Over ℂ B) :
    IsPseudoUnitary T.center.C ↔ IsPseudoUnitary B :=
  (Fermionic.extends_center T).pseudoUnitary_iff.symm.trans (pseudoUnitary_center_iff B)

theorem Over.unitaryModel_iff (T : Over ℂ B) :
    Nonempty (UnitaryModel T.center.C) ↔ Nonempty (UnitaryModel B) :=
  (Fermionic.extends_center T).unitaryModel_iff.symm.trans UnitaryModel.center_iff

/-- A relative-center presentation on an actual unitary fusion category. -/
def IsUnitaryRelativeCenter (X : Model ℂ) : Prop :=
  ∃ (B : Type 1) (_ : Category.{0} B) (_ : UFC B) (T : Over ℂ B),
    Nonempty (LinearBraidedEquivalence ℂ X.C T.center.C)

/-- The intrinsic conditions for a unitary relative-center presentation. -/
theorem isUnitaryRelativeCenter_iff (X : Model ℂ) :
    IsUnitaryRelativeCenter X ↔ Nonempty (UnitaryModel X.C) ∧ classOf X = 0 := by
  constructor
  · rintro ⟨D,c,f,T,e⟩
    exact ⟨((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr e).isTensorEquivalent.unitaryModel_iff.mpr
      (T.unitaryModel_iff.mpr ⟨UnitaryModel.ofUnitary D⟩),
      (class_eq_zero_iff_isRelativeCenter X).mpr ⟨D,c,inferInstance,T,e⟩⟩
  · rintro ⟨u,z⟩
    obtain ⟨U,j,hj,q⟩ := (class_eq_zero_iff_centerExtension X).mp z
    have h : Fermionic.Extends X U := ⟨j,hj⟩
    obtain ⟨D,c,f,⟨e⟩⟩ := (Witt.isUnitaryCenter_iff U).mpr
      ⟨h.unitaryModel_iff.mpr u, (Witt.isCenter_iff_hasLagrangian U).mp q⟩
    exact ⟨D,c,f,relativeCenter_of_minimal j hj e⟩

end CatLib.SuperWitt
