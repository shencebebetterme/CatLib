/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:44:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RecoupledCenter
public import CatLib.FusionCategory.Frobenius.CharacterTransfer

/-! # Theorem 1.1 from three inputs on a fixed presentation of each center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open RecoupledCenter Contraction BraidCoordinates
attribute [local instance] FusionCategory.center centerRigid RigidForm.fusion RigidForm.rigid
  RecouplingPresentation.monoidal RecouplingPresentation.linear RecoupledCenter.braiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)

omit [Fintype (SimpleClass C)] in
local instance inverseAdditive : P.equiv.inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

omit [Fintype (SimpleClass C)] in
local instance inverseLinear : P.equiv.inverse.Linear ℂ :=
  Equivalence.inverseLinear (R := ℂ) P.equiv

def CenterInputs : Prop :=
  let r := RecoupledCenter.ribbon P p hp
  let := SimpleClass.fintype ℂ P.form.Space
  HighUnitBraidCharacters ℂ P.form.Space ∧
    ∃ cup cap : P.I → ℂˣ,
      BraidExpansion ℂ r (VacuumArrows P.form cup cap) ∧
      BraidCoordinates.Transfer P.form cup cap r p P.equiv.inverse
        (∑ i : SimpleClass P.form.Space, ribbonSimpleDimensionOver ℂ r i ^ 2)

theorem exceptional_of_center_inputs (h : CenterInputs P p hp) : ExceptionalTraceEstimates p := by
  let := SimpleClass.fintype ℂ P.form.Space
  obtain ⟨hc,cup,cap,ha,ht⟩ := h
  apply exceptional_of_characters P.form cup cap (RecoupledCenter.ribbon P p hp)
    (RecoupledCenter.modular P p hp) p P.equiv.inverse hp _ ha hc ht
  exact fun X _ => RecoupledCenter.dimension P p hp X

def AllCenterInputs : Prop :=
  ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A] [Fintype (SimpleClass A)]
    (q : PivotalStructure A) (hq : q.IsSpherical),
    CenterInputs (FusionCategory.recouplingPresentation ℂ (Center A)) q hq

theorem divisibility_of_center_inputs (h : AllCenterInputs)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_exceptional_traces
    (fun B _ _ _ q hq => exceptional_of_center_inputs _ q hq (h B q hq)) A

end CatLib.Frobenius
