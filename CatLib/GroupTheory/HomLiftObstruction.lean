/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:08:19 +08:00
-/
module

public import CatLib.GroupTheory.HomLiftCorrection
public import CatLib.GroupTheory.ExtensionAction

/-! # The obstruction to multiplicative lifts with abelian kernel

Only the kernel is assumed commutative. Its coefficient action is the
quotient action of the pullback extension and need not be trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomLift

open ExtensionH2
set_option backward.isDefEq.respectTransparency false
universe u
variable {E G : Type u} {H : Type*} [Group E] [Group H] [Group G]
    {p : E →* H} {ρ : G →* H} [IsMulCommutative p.ker]

local instance kernelGroup (p : E →* H) [IsMulCommutative p.ker] : CommGroup p.ker where
  mul_comm := IsMulCommutative.is_comm.comm

variable (h : ∀ g, ρ g ∈ p.range)

/-- The pullback extension class, defined before choosing a group lift. -/
def obstruction₂ := extensionClass (hasQuotientAction (A := p.ker) (extension h))

theorem obstruction₂_eq_zero_iff :
    obstruction₂ h = 0 ↔ Nonempty (Lift p ρ) :=
  (extensionClass_eq_zero_iff (hasQuotientAction (A := p.ker) (extension h))).trans
    (splittingEquiv h).nonempty_congr

/-- In the abelian case the nonabelian conjugacy quotient has the usual
description by group cohomology in degree one. -/
def abelianClassEquiv (τ : Lift p ρ) :
    groupCohomology (twistedCoefficients (A := p.ker) (action τ)) 1 ≃ Classes p ρ :=
  (NonabelianH1.abelianEquiv (A := p.ker) (action τ)).symm.trans (classEquiv τ)

end CatLib.HomLift
