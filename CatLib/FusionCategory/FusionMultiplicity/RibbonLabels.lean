/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:36:49 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.RibbonChannels
public import CatLib.TensorCategory.Ribbon.ScalarRealization
import CatLib.CategoryTheory.Monoidal.Duality.MonoidalFamily

/-! # The unit and dual labels of a rigid recoupling model

A comparison of exact pairings identifies the chosen categorical dual
with the prescribed dual label over any ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace RigidForm
variable (P : N.RigidForm k)

/-- The tensor unit is the homogeneous line at the prescribed unit label. -/
theorem unit_eq :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    fusionUnitClass k = e N.unit := by
  rfl

/-- The dual label agrees with the dual simple class, independently of
the choice of right duals in the realization. -/
theorem dual_eq (i : I) :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    fusionDualClass k (e i) = e (P.dual i) := by
  let := P.rigid
  intro e
  let u (a : I) : (e a).rep ≅ P.data.simpleLine a := SimpleClass.repOfIso (GradedVec.line k a)
  let := P.data.exactPairingOfVacuum i (P.dual i) (P.uniqueVac i) (P.invertible i).ne_zero
    (P.snake i)
  let v : HasRightDual.rightDual (e i).rep ≅ P.data.simpleLine (P.dual i) :=
    ExactPairing.rightMateIso (u i)
  exact SimpleClass.eq_of_iso (fusionDualClassRepIso k (e i) ≪≫ v ≪≫ (u (P.dual i)).symm)

/-- Ribbon compatibility amounts to matching dual labels and monodromy on
the complete multiplicity spaces. -/
theorem channels_iff (b : BraidedCategory P.Space) (B : BraidingSymbols P.data)
    (h : P.data.HasBraidingMatrices b B.R) (θ : I → kˣ) :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    RibbonStructure.ChannelConditions (θ ∘ e.symm) ↔
      (∀ i, θ (P.dual i) = θ i) ∧ B.HasMonodromy θ := by
  let := P.rigid
  intro e
  have hd (i : I) : e.symm (fusionDualClass k (e i)) = P.dual i :=
    congrArg e.symm (P.dual_eq i) |>.trans (e.symm_apply_apply _)
  have mon : BraidingTwist.MatchesMonodromy (θ ∘ e.symm) ↔ B.HasMonodromy θ :=
    P.data.monodromy_iff b B h θ
  rw [← mon]
  constructor
  · intro c
    exact ⟨fun i => by simpa only [Function.comp_apply, hd, e.symm_apply_apply] using c.dual (e i),
      c.monodromy⟩
  · rintro ⟨w,m⟩
    refine ⟨?_, m⟩
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [Function.comp_apply, hd, e.symm_apply_apply, w]

/-- The numerical R and vacuum F equations describe exactly the unique
ribbon structure with the given twists and dimensions on the model.
No algebraic closure or nonzero characteristic restriction is required. -/
theorem existsUnique_ribbon_iff (b : BraidedCategory P.Space) (B : BraidingSymbols P.data)
    (h : P.data.HasBraidingMatrices b B.R) (θ : I → kˣ) (d : I → k) :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    (∃! r : RibbonStructure P.Space, ∀ i,
      r.θ.hom.app (e i).rep = (θ i : k) • 𝟙 (e i).rep ∧
      FusionCenter.ribbonTrace k r (e i).rep (𝟙 _) = d i) ↔
    (∀ i, θ (P.dual i) = θ i) ∧ B.HasMonodromy θ ∧ P.HasDimensions B θ d := by
  let := P.rigid
  intro e
  rw [RibbonStructure.existsUnique_trace_iff]
  exact (and_congr (P.channels_iff b B h θ) (P.closure_iff b B h θ d)).trans and_assoc

end RigidForm
end CatLib.FusionMultiplicity.Rules
