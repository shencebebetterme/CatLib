/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:34:00 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionMarkovTraceAll
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Indicators.HigherIndicatorFormula
public import CatLib.FusionCategory.Indicators.HigherRotationCoordinates

/-! # The induction cut with an inserted central monodromy

The end coefficient contains the inserted monodromy. Its value on the full
dual tensor word, paired against the rotation test, computes the exact
unnormalized ribbon trace.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The negative-twist trace with a central loop inserted equals the global
dimension times the explicit twisted unit coefficient on the full word. -/
theorem induction_monodromy_inverseTwist_contraction (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (W : Center C) (V : C) (n : ℕ) :
    let Z := centralInductionObj ℂ V
    let T := (Vᘁ : C)
    let s := FusionCenter.endCounitSection ℂ V ≫ (monodromyLoop p Z W).f
    let F := (inductionEndEquiv ℂ V V s).app (appendTensor T n T)
    let G := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    let u := (End.of (r.θ.inv.app Z) ^ (n+1)).asHom
    ribbonTrace ℂ r Z (monodromyLoop p Z W ≫ u) =
      G * (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
        (End.of (η_ V T ≫ iterateEndRotation p n T F ≫ ε_ V T)) := by
  intro Z T s F G u
  rw [ribbonMarkovTrace_all p hs r ht]
  apply congrArg (G * ·)
  apply (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  have h := inverseTwist_power_coefficient ℂ p r.toBraidingTwist ht V s n
  simpa only [quantumDimension,AlgEquiv.apply_symm_apply,Center.comp_f,s,Category.assoc] using h

end CatLib
