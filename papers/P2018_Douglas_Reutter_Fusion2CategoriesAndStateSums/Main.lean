/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.HomModule.Reconstruction
public import CatLib.TwoCategory

/-! # Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds

Read alongside [arXiv:1812.11933](https://arxiv.org/abs/1812.11933).
See also [paper 87 on simple objects and loops](../../docs/papers/Higher.md#p87).
The [proof guide](README.md) records the hypotheses and the
proof of Theorem 3.3.13. Composition in Lean runs
from left to right.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/- §§1.1–1.2. The decomposition of objects is explicit in the input. -/
#check TwoCategory.DirectSum
#check SimpleObject
#check FinitePresemisimple
#check simple_iff_end_fusion
#check comp_ne_zero
#check componentSetoid
#check homDim_self
#check Linked.loopDim_eq
#check componentDim_componentOf
#check dimension_eq_sum
#check dimension_ne_zero

/- §§1.3–1.4 and Appendix A. Splittings, the module model and reconstruction. -/
#check SeparableMonad
#check SeparableSplitting
#check IsCondensationComplete.separable_iff_splits
#check finiteSemisimple_iff
#check ModCat.finitePresemisimple
#check ModCat.finiteSemisimple_iff_condensationComplete
#check Comparison.exists_reconstruction
#check CategoryTheory.Bicategory.exists_multifusion_equivalence_semisimpleModuleCat
#check SemisimpleModuleCat.exists_relativeProduct

/- §2.1. Semistrict tensor product and the two finiteness conditions. -/
#check Gray.MonoidStructure
#check Gray.MonoidStructure.DualPair
#check Gray.TensorLinear
#check Gray.IsPrefusion
#check LinearGrayCat.tensorActions_ofTensorActions
#check Gray.TensorLinear.hasDuals_iff
#check Gray.MonoidStructure.actions_braided
#check Gray.IsFusion.prefusion
#check Gray.IsPrefusion.dimension_ne_zero
#check Gray.IsFusion.omega

#check end_isMultifusion
#check Gray.IsMultifusion.omega
#check Gray.IsFusion.unit_generates
#check Gray.IsFusion.stronglyFusion_iff_rank_one
#check Gray.IsStronglyFusion.omegaEquivalenceSmall
#check Gray.IsFusion.reconstruction

open CatLib.TwoCategory.StateSum

/- §2.2. Open twists, the circular wrinkle equation, Proposition 2.2.9
and the converse in Remark 2.2.12. -/
#check Planar.cyclic_left
#check Planar.cyclic_right
#check Surface.leftSharp
#check Surface.sharp
#check Surface.MateCoherence
#check Surface.FoldAdjoints.overTwist
#check Surface.FoldAdjoints.underTwist
#check Surface.FoldAdjoints.SurfaceRibbon
#check Surface.Ribbon.circular_wrinkle
#check Surface.FoldAdjoints.SurfaceRibbon.trace_eq
#check Surface.FoldAdjoints.SurfaceRibbon.circular
#check Surface.FoldAdjoints.SurfaceRibbon.traceData
#check Skeleton.ribbonTraceData
#check Surface.FoldAdjoints.backCap_defect
#check objectMate_isEquivalence
#check Surface.backLinear_radical
#check Surface.FoldAdjoints.surfaceRibbon_iff_trace
#check Surface.FoldAdjoints.surfaceRibbon_iff_simple

/- §2.3. Sphericality, pivotal equivalences and perfect pairings. -/
#check Surface.Circular
#check Surface.PivotalTraceData
#check Surface.spherical_iff
#check Gray.IsPrefusion.spherical
#check Ambi.IsPivotalEquivalence
#check Surface.Circular.dim_eq_of_pivotal
#check Surface.Circular.pivotal_iff_rightDim_one
#check Surface.FoldAdjoints.surfaceRibbon_iff_fourClosures
#check Planar.right_id_ne_zero
#check Planar.dimension_ne_zero
#check Planar.sphere_ne_zero
#check Surface.radical
#check Surface.strandPerfect

open CatLib.TwoCategory.StateSum.TenJ

/- §3. Both orientations and the normalized contraction on fixed incidence data. -/
#check Tetra.perfect
#check Tetra.backPerfect
#check Tetra.backCopairing_eq_copairing
#check Network.backState_eq_frontState
#check Network.mixedValue_eq_sum
#check Simplex.zPos_apply
#check Simplex.zNeg_apply
#check Network.amplitude_eq_sum
#check Geometry.partition
#check Surface.isPrefusion
#check Geometry.partition_pivotal
#check Geometry.partition_back
#check Geometry.partition_ribbon
#check Incidence.evaluate

/- Theorem 3.3.13. Singular oriented PL four-manifolds and arbitrary label skeletons. -/
#check FinitePresemisimple.isSimple_iff
#check Gray.MonoidStructure.isRightDual_iff
#check Surface.ofStrict_frontCap
#check Surface.ofStrict_backCap
#check Surface.isSpherical_of_mates
#check Gray.IsPrefusion.trace_eq_backTrace
#check Gray.IsPrefusion.simpleDim_eq_denominator
#check Gray.IsPrefusion.finite_states
#check Gray.IsPrefusion.stateSum_dual_basis
#check Gray.IsPrefusion.stateSumWith_independent
#check Gray.IsPrefusion.stateSumWith_bistellar
#check Gray.IsPrefusion.stateSumWith_pl
#check Gray.IsPrefusion.stateSum_pl
#check Gray.IsPrefusion.stateSum_pl_of_mates
#check Gray.IsPrefusion.existsUnique_stateSum

/- §4.1.4. Keep edge objects fixed and change the triangle representatives. -/
#check Simplex.Change.form_invariance
#check Network.Change.action_comp_boundary
#check Network.Change.frontValue
#check Geometry.amplitude_change
#check Geometry.partition_change

/- Lemma 4.1.5. Transport the boundary labels and compute the scalar factors.
The 4-simplex trace below is on the transported composite coupon. -/
#check Planar.rightDim_equivalence_mul_inv
#check Surface.Circular.dim_equivalence_scale
#check Edge.weightOf_equivalence
#check Surface.Circular.dim_triangle_scale_iso
#check Tetra.Rebase.left
#check Tetra.Rebase.right
#check Tetra.Rebase.pairing
#check Tetra.Rebase.copairing_scale
#check Network.frontState_congr_scale
#check Simplex.Rebase.send
#check Simplex.Rebase.trace_coupon
#check Incidence.LinkEuler
#check Incidence.discrepancy_eq_one
#check Sphere.linkEuler
#check Edge.cancel_weights

/- §4.3, Figures 13–14. Composition, its trace adjoint, and the two
types of channel sum used in the pentagon calculation. -/
#check CyclicTrace.cut_transpose
#check CyclicTrace.simple_inverse
#check Gray.MonoidStructure.mate_interchanger
#check shortEquiv_single
#check Simplex.shortSide
#check Simplex.shortSide_single
#check Simplex.shortSide_inverse
#check Simplex.longSide_single
#check Simplex.shortSide_reassociate
#check Simplex.reassociate_eq
#check Simplex.reassociate_zPos
#check Simplex.shortSide_zNeg
#check Surface.Circular.sew_factorization

/- Appendix B, in order. B.5 uses the opposite-fold convention C7. -/
#check Surface.dim_comp
#check Surface.dim_additive
#check Surface.PivotalTraceData.precomposition
#check Surface.PivotalTraceData.incoming
#check Surface.PivotalTraceData.fusion
#check Surface.PivotalTraceData.factor_dimension
#check Surface.PivotalTraceData.total_factorization
