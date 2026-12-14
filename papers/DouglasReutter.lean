module

public import CatLib.TwoCategory

/-! # Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds

Read alongside [arXiv:1812.11933](https://arxiv.org/abs/1812.11933).
The [proof guide](DouglasReutter/README.md) records hypotheses, partial
results and open steps toward Theorem 3.3.13. Composition in Lean runs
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
#check Linked.loopDim_eq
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

/- §2.1. Semistrict tensor product and the two finiteness conditions. -/
#check Gray.MonoidStructure
#check Gray.MonoidStructure.DualPair
#check Gray.TensorLinear
#check Gray.IsPrefusion
#check Gray.IsFusion.prefusion
#check Gray.IsPrefusion.dimension_ne_zero
#check Gray.IsFusion.omega

open CatLib.TwoCategory.StateSum

/- §§2.2–2.3. The trace fragment of the pivotal calculus and nondegeneracy. -/
#check Planar.cyclic_left
#check Planar.cyclic_right
#check Surface.Circular
#check Surface.PivotalTraceData
#check Surface.spherical_iff
#check Gray.IsPrefusion.spherical
#check Planar.right_id_ne_zero
#check Planar.dimension_ne_zero
#check Planar.sphere_ne_zero
#check Surface.radical
#check Surface.strandPerfect

open CatLib.TwoCategory.StateSum.TenJ

/- §3. Both orientations and the normalized contraction on fixed incidence data. -/
#check Tetra.perfect
#check Simplex.zPos_apply
#check Simplex.zNeg_apply
#check Network.amplitude_eq_sum
#check Geometry.partition
#check Surface.isPrefusion
#check Geometry.partition_pivotal
#check Incidence.evaluate

/- §4.1.4. Keep edge objects fixed and change the triangle representatives. -/
#check Simplex.Change.form_invariance
#check Network.Change.action_comp_boundary
#check Network.Change.frontValue
#check Geometry.amplitude_change
#check Geometry.partition_change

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
