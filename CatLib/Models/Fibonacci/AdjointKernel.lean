/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:36:18 +08:00
-/
module

public import CatLib.Models.Fibonacci.OtherRoot
public import CatLib.FusionCategory.Center.AdjointKernel

/-! # A spherical counterexample to the unqualified adjoint kernel identity -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open FusionCenter.Restriction

theorem non_pseudo_unitary :
    ∃ X : Witt.Model ℂ, AdmitsSphericalStructure X.C ∧ ¬ IsPseudoUnitary X.C := by
  let X := Witt.ofCategory ℂ Category
    (ribbon.isModular_iff_isMugerNondegenerate.mp modular)
  obtain ⟨σ,h,n⟩ := other_root X pseudoUnitary global_polynomial
  exact ⟨X.conjugate σ.toRingEquiv,h,n⟩

/-- Even for a nondegenerate braided category with a spherical structure,
the Perron character need not correspond to an invertible central object. -/
theorem adjoint_counterexample :
    ∃ X : Witt.Model ℂ, AdmitsSphericalStructure X.C ∧
      letI := SimpleClass.fintype ℂ X.C
      letI := FusionCategory.center ℂ X.C
      letI := SimpleClass.fintype ℂ (Center X.C)
      ∀ (p : PivotalStructure X.C) (hs : p.IsSpherical),
        ¬ KernelIdentity (ribbonCenterOfSpherical ℂ p hs) := by
  obtain ⟨Y,h,n⟩ := non_pseudo_unitary
  refine ⟨Y,h,?_⟩
  let := SimpleClass.fintype ℂ Y.C
  let := FusionCategory.center ℂ Y.C
  let := SimpleClass.fintype ℂ (Center Y.C)
  exact fun p hs e => n ((identity_iff p hs (ribbonCenterOfSpherical ℂ p hs) (centerBraidingTwist_induced p)).mp e)

end CatLib.Fibonacci
