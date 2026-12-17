/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:09:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedSource
public import CatLib.FusionCategory.Frobenius.TargetPairs

/-! # Exceptional bounds from the braid inputs and target presentations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)

variable [Fintype (SimpleClass C)]
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)

def Targets : Prop :=
  ∀ v ∈ exceptionalPlaces p, ∀ w : AbsoluteValue ℂ ℝ≥0,
    (∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z) →
    ∀ hw : IsNonarchimedean w, HasSphericalCompleteness w → Function.Surjective w →
    ∀ (d : FusionTree P.I × FusionTree P.I → ℕ) (l : Lattice ℂ P.form.line d)
      (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
        (moves P.form cup cap) w l),
    ∃ (x : ∀ A, SumFrame P.form.line (P.equiv.inverse.obj A))
      (E : Type 1) (_ : Category.{0} E) (_ : FusionCategory ℂ E) (_ : Fintype (SimpleClass E))
      (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (_ : T.tensor.obj.Monoidal),
      (source P p hp q hr hw h x T).Compatible p

theorem exceptional
    (ha : BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form cup cap))
    (hc : HighUnitBraidCharacters ℂ P.form.Space)
    (ht : Targets P p hp q hr) : ExceptionalTraceEstimates p := by
  intro v hv
  let := SimpleClass.fintype ℂ P.form.Space
  obtain ⟨w,hw,hn,hs,hu,d,l,h⟩ := word_lattice_of_characters P.form cup cap
    (ribbon P p hp) (modular P p hp) v (factor P p hp) rfl ha hc
  obtain ⟨x,E,_,_,_,T,_,m⟩ := ht v hv w hw hn hs hu d l h
  exact ⟨w,hw,(source P p hp q hr hn h x T).contractive p hp v hw hs hu (factor_ne P p hp) m⟩

def Inputs : Prop :=
  HighUnitBraidCharacters ℂ P.form.Space ∧
    ∃ (a : BraidCoordinates.Pairings P.form) (u v : P.I → ℂˣ)
      (h : BraidCoordinates.Pairings.Realizes P.form a u v),
      BraidExpansion ℂ (ribbon P p hp) (VacuumArrows P.form u v) ∧ Targets P p hp a h

def AllInputs : Prop :=
  ∀ (B : Type 1) [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (r : PivotalStructure B) (hs : r.IsSpherical),
    Inputs (FusionCategory.recouplingPresentation ℂ (Center B)) r hs

theorem divisibility (h : AllInputs) (A : Type*) [Category* A] [FusionCategory ℂ A] :
    Divisibility A := by
  apply divisibility_of_exceptional_traces
  intro B _ _ _ r hs
  obtain ⟨hc,a,u,v,hr,ha,ht⟩ := h B r hs
  exact exceptional _ r hs a hr ha hc ht

end CatLib.Frobenius.RecoupledCenter
