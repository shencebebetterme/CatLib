/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:02:15 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.FusionCategory.Center.DualDimension
public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.Dimension.Morita
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Center.RestrictionSpectrum

/-! # Positive ribbon modular data under a braided equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
attribute [local instance] centerRigid

section Positive
variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
  {r : RibbonStructure C} {s : RibbonStructure D}
  (hr : PositiveRibbon r) (hs : PositiveRibbon s)
  (E : LinearBraidedEquivalence ℂ C D)
include hr hs

/-- Positive ribbon twists agree on corresponding simple classes. -/
theorem PositiveRibbon.twist_map (i : SimpleClass C) :
    twistScalar ℂ s (SimpleClass.mapEquivalence E.equiv.functor i) = twistScalar ℂ r i := by
  let F := E.equiv.functor
  let j := SimpleClass.mapEquivalence F i
  let f : j.rep ≅ F.obj i.rep := SimpleClass.mapRepIso F i
  have h : f.hom ≫ s.θ.hom.app (F.obj i.rep) = s.θ.hom.app j.rep ≫ f.hom :=
    s.θ.hom.naturality f.hom
  rw [hr.map_twist hs F E.equiv.fullyFaithfulFunctor, ← twistScalar_smul_id ℂ s j] at h
  have nz : f.hom ≠ 0 := by
    intro z
    apply id_nonzero j.rep
    rw [← f.hom_inv_id, z, zero_comp]
  apply smul_left_injective ℂ nz
  change twistScalar ℂ s j • f.hom = twistScalar ℂ r i • f.hom
  exact (show _ = (twistScalar ℂ s j • 𝟙 j.rep) ≫ f.hom by
    rw [Linear.smul_comp, Category.id_comp]).trans (h.symm.trans (by
      rw [Linear.comp_smul, Category.comp_id]))

/-- Balancing computes the Hopf-link matrix from the fusion coefficients,
simple dimensions and twist scalars. All three are preserved. -/
theorem PositiveRibbon.sMatrix_map (i j : SimpleClass C) :
    s.sMatrix ℂ (SimpleClass.mapEquivalence E.equiv.functor i)
      (SimpleClass.mapEquivalence E.equiv.functor j) = r.sMatrix ℂ i j := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  have nz (x : SimpleClass C) : twistScalar ℂ r x ≠ 0 :=
    (twistScalar_isOfFinOrder ℂ r x (Vafa.simpleTwist_isOfFinOrder ℂ r x)).isUnit.ne_zero
  let F := E.equiv.functor
  let e := SimpleClass.equivOfEquivalence E.equiv
  let f (x : SimpleClass C) : (e x).rep ≅ F.obj x.rep := SimpleClass.mapRepIso F x
  have twist (x) : twistScalar ℂ s (e x) = twistScalar ℂ r x := hr.twist_map hs E x
  change s.sMatrix ℂ (e i) (e j) = _
  apply mul_left_cancel₀ (mul_ne_zero (nz i) (nz j))
  rw [sMatrix_balancing_sum, ← twist i, ← twist j, sMatrix_balancing_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fusionMultiplicity_congr ℂ (f i) (f j) (f x), fusionMultiplicity_map ℂ F,
    twist, hs.dimension_eq_fpDim, hr.dimension_eq_fpDim, fusionFPDim_iso ℂ (f x),
    fusionFPDim_map ℂ F (fun U V => (Functor.Monoidal.μIso F U V).symm)
      (Functor.Monoidal.εIso F).symm]

end Positive

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- Pseudo-unitarity transfers along a braided equivalence of centers. -/
theorem pseudoUnitary_of_centers (E : LinearBraidedEquivalence ℂ (Center C) (Center D))
    (pu : IsPseudoUnitary C) : IsPseudoUnitary D := by
  let := SimpleClass.fintype ℂ D
  obtain ⟨a,h⟩ := pu
  let t := simpleDoubleDualIso (C := D) ℂ
  exact ⟨t,(categoricalDim_eq_of_centerEquivalence ℂ E.equiv a t).symm.trans
    (h.trans (congrArg Complex.ofReal E.symm.moritaOfCenters.globalFPDim))⟩

/-- A spherical structure on the base with positive simple dimensions
induces a positive ribbon on the center. -/
theorem exists_positive_center_pivot (pu : IsPseudoUnitary C) :
    letI := FusionCategory.center ℂ C
    letI := BraidedFusionCategory.ofExisting ℂ (Center C)
    ∃ (p : PivotalStructure C) (hs : p.IsSpherical),
      PositiveRibbon (ribbonCenterOfSpherical ℂ p hs) := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  let t := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p t.toBraidingTwist := centerBraidingTwist_induced p
  refine ⟨p,hs,fun i => ?_⟩
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, centerDimension_eq_pivotalDimension p t ht,
    ← fpDim_center_underlying, pivotalDimension_sum_simples, fusionFPDim_sum_simples,
    Complex.ofReal_sum]
  simp only [p.dimension_eq_fpDim_of_positive h, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The denominator of the normalized S matrix is intrinsic. -/
theorem spherical_sum_eq_of_centers (E : LinearBraidedEquivalence ℂ (Center C) (Center D))
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (p : PivotalStructure C) (q : PivotalStructure D) (hp : p.IsSpherical) (hq : q.IsSpherical) :
    (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) =
    ∑ i : SimpleClass D, pivotalDimension ℂ q i.rep ^ 2 := by
  let a := simpleDoubleDualIso (C := C) ℂ
  let b := simpleDoubleDualIso (C := D) ℂ
  rw [← intrinsic_eq_spherical a p hp, ← intrinsic_eq_spherical b q hq]
  exact categoricalDim_eq_of_centerEquivalence ℂ E.equiv a b

end CatLib.FusionCenter
