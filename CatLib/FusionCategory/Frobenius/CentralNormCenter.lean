/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:42:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidInputs
public import CatLib.FusionCategory.Frobenius.CentralNormDiagonal

/-! # Lemma 8.2 from the lattice of the recoupled center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct DiagonalObject Limits
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding braided fusionProductCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}
    {w : AbsoluteValue ℂ ℝ≥0} {d : FusionTree P.I × FusionTree P.I → ℕ}
    {l : Lattice ℂ P.form.line d}

local notation "T" => ofFusion ℂ C Cᴹᵒᵖ

/-- Starting with the center lattice, use the same norm on the target
for all central objects. Each positive power has its own presentation. -/
theorem lemma82 (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (hw : IsNonarchimedean w) (ht : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
      (moves P.form cup cap) w l) :
    ∃ (Q : TargetTags ℂ (FusionProduct ℂ C Cᴹᵒᵖ)) (s : WordMoves Q.Word)
      (a : WordCoordinates s (Q.pivot (delignePivotal ℂ (T) p)) w),
      a.norm.HasWordSums ∧ a.norm.HasScalarLifts (Q.bare (obj ℂ (T))) ∧
      ∀ A : Center C, ∃ f : MarkedPowers (T) Q A,
        a.norm.size (actionPartialTrace (Q.pivot (delignePivotal ℂ (T) p)) (f.act 0)) ≤ 1 := by
  let S := ofFusion ℂ P.form.Space P.form.Spaceᴹᵒᵖ
  let := SimpleClass.fintype ℂ (FusionProduct ℂ P.form.Space P.form.Spaceᴹᵒᵖ)
  let := SimpleClass.fintype ℂ P.form.Space
  let := P.equiv.inverseMonoidal
  let : P.equiv.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : P.equiv.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) P.equiv
  let : P.equiv.functor.Braided := RecoupledCenter.braided P
  let t := Partner.extend (BraidCoordinates.Pairings.partner P.form q)
  have hc := crossings P.form h
  have b := BraidCoordinates.two_sided P.form h q hr (ribbon P p hp)
  have hv : (prepared P.form S).frame (𝟙_ _) =
      SumFrame.unit (Exterior.unitIso S (unitLine P.form)) :=
    Presentations.layout_unit (Exterior.presentations S P.form.line (labels P.form).surjective)
      (Exterior.unitIso S (unitLine P.form))
  obtain ⟨z,u,hc',hp'⟩ := CentralLift.structural S P.equiv (prepared P.form S)
    (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw) h
    (unitLine P.form) hv p hp t b hc
  let x (A : Center C) := (BraidCoordinates.presentations P.form).frame (P.equiv.inverse.obj A)
  obtain ⟨a,hs,hl,ha⟩ := CentralLift.lemma82 S (T) P.equiv (prepared P.form S)
    (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw) h
    (unitLine P.form) (associators P.form h) (unitors P.form h) t (dualBounds P.form h q hr)
    (BraidCoordinates.Pairings.mates P.form q hr h) (x (centralGenerator C))
    (fun j => x j.rep) u _ ht hu
    (coherent P.form h S (ribbon P p hp).isSpherical hw (factor_ne P p hp) (factor_le P p hp hw))
    hc' z hp'
  exact ⟨SourceMark.tags u,_,a,hs,hl,fun A => ⟨_,ha A (x A)⟩⟩

end CatLib.Frobenius.RecoupledCenter
