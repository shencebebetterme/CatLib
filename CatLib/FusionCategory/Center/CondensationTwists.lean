/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:51:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchSupport
public import CatLib.FusionCategory.Center.VacuumTwists
public import CatLib.Modular.ReverseRibbonData
public import CatLib.FusionCategory.Dimension.CondensationIndex
public import CatLib.FusionCategory.LocalModuleGauss
public import CatLib.FusionCategory.Signature.Sign
public import CatLib.Modular.SplitCriterion
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.Modular.CenterHigherCharge

/-! # Spherical descent for a twist-free connected étale algebra -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter Witt CentralCondensation PivotalDescent
open scoped Classical Matrix ComplexConjugate
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable (X : Witt.Model ℂ) (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure X.C) (ht : r.θ.hom.app A = 𝟙 A)

/-- The center of the category of right modules carries a ribbon structure
inducing the reversed ambient twist and the inherited local twist. -/
theorem condensation_twists :
    letI := h.1.1
    letI := RightModules.rigid ℂ A h.1.2
    letI := RightModules.fusion ℂ A h
    letI := braidedFusion ℂ A h
    let w := X.condensationProduct A h
    let a : RibbonStructure X.reverse.C := r.reverse
    let b := ribbon ℂ A h r ht
    ∃ (p : PivotalStructure (RightModules A)) (hp : p.IsSpherical),
      (∀ i : SimpleClass X.reverse.C, (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.F.obj i.rep) =
        twistScalar ℂ a i • 𝟙 (w.F.obj i.rep)) ∧
      (∀ j : SimpleClass (LocalModules A), (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.G.obj j.rep) =
        twistScalar ℂ b j • 𝟙 (w.G.obj j.rep)) := by
  let := SimpleClass.fintype ℂ X.C
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let w := X.condensationProduct A h
  let a : RibbonStructure X.reverse.C := r.reverse
  let b : RibbonStructure (X.condense A h).C := ribbon ℂ A h r ht
  let := w.brF
  let := w.addF
  let := w.linF
  let := w.ff.full
  let := w.ff.faithful
  let U := Monad.forget (rightModuleMonad A)
  let adj : (w.F ⋙ Center.forget (RightModules A)) ⊣ U :=
    (RightModules.freeAdjunction A).ofNatIsoLeft (inductionForgetIso A).symm
  have dom : ∀ M : RightModules A, ∃ V, Nonempty (Retract M (w.F.obj V).1) := by
    intro M
    let i := (RightModules.nonempty_freeRetract h.1.2 M).some
    exact ⟨M.A, ⟨i.trans (Retract.ofIso ((inductionForgetIso A).symm.app M.A))⟩⟩
  have fix : FixesUnit w.F a.toBraidingTwist := by
    apply (fixesUnit_iff w.F U adj a.toBraidingTwist).mpr
    change r.θ.inv.app A = 𝟙 A
    apply (cancel_epi (r.θ.hom.app A)).mp
    erw [Iso.hom_inv_id_app, ht, Category.id_comp]
    rfl
  obtain ⟨p, hp⟩ := (exists_induced_iff w.F a.toBraidingTwist dom).mpr fix
  have sp : p.IsSpherical := by
    apply (isSpherical_iff_slope p).mpr
    have e := (PivotalDescent.slope_pow_iff w.F a.toBraidingTwist p hp dom 1).mpr
      ((pivotalSlopeAut_pow_eq_one_iff _ _).mpr (by
        simpa only [pow_one] using (isSpherical_iff_slope _).mp a.isSpherical))
    simpa only [pow_one] using e
  have hr := hp.twist_on_simple (r := a) sp
  refine ⟨p, sp, hr, ?_⟩
  intro j
  obtain ⟨i, hi⟩ := branch_support A j
  apply w.twist_of_vacuum p sp (s := b) hr j (fusionDualClass ℂ i)
  · rw [condensation_vacuum, fusionDualClass_involutive]
    exact hi
  · have nz : restrictionCoeff ℂ (forget A) i j ≠ 0 := by
      intro z
      exact hi (congrArg (Nat.cast : ℕ → ℂ) z |>.trans Nat.cast_zero)
    have e : twistScalar ℂ r i = twistScalar ℂ b j :=
      twistScalar_eq_of_restriction ℂ r (ribbon ℂ A h r ht) (forget A) (fun _ => rfl) i j nz
    rw [show twistScalar ℂ a (fusionDualClass ℂ i) = _ from reverseRibbon_twist r _,
      ribbonTwist_dual, ← e]
    exact inv_mul_cancel₀ (Vafa.twistUnit ℂ r i).ne_zero

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass (LocalModules A))]

/-- The ratio of the two restriction composites is determined by the
global dimension of the spherical category of all modules. -/
theorem branch_equation :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∃ d : ℂ, (∀ σ : ℂ ≃+* ℂ, ∃ x : ℝ, 0 < x ∧ σ d = (x : ℂ)) ∧
      (∑ i : SimpleClass X.C, ribbonSimpleDimension r i ^ 2) •
        (branchMatrix A * (ribbon ℂ A h r ht).sMatrix ℂ) =
      d • (r.sMatrix ℂ * branchMatrix A) := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let d := TensorCategory.globalDim ℂ (RightModules A)
  refine ⟨d, Signature.Positive.of_algebraic
    (FusionCategory.intrinsicDim_totallyPositive ℂ (RightModules A)), ?_⟩
  have eq := sMatrix_restriction_over ℂ r A h ht
  change _ = d • (r.sMatrix ℂ * branchMatrixOver ℂ A)
  rw [eq, ← mul_smul, RightModules.intrinsicDim_mul_ribbonDim ℂ A h X.nd r ht,
    r.intrinsicDim_eq_sum ℂ]

end CatLib.LocalModules
