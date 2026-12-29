/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:26 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Indicator
public import CatLib.Classification.RankFive.Cubic.Reconstruction
public import CatLib.FusionCategory.Sphericalization.DimensionFieldConductor
public import CatLib.FusionCategory.Indicators.PerronFourier

/-! # Perfect rank five in cubic degree

Following the strategy of Palcoux, hexagon:2611.00986v3, §13, pp. 24–26,
we combine two indicator estimates and a shortest vector in the cubic
order. A finite divisibility calculation fixes the global dimension.
The three conjugates then determine all the simple dimensions, and
duality recovers the entire table without a choice of braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CyclicCubic BalancedCover
  FusionCenter FusionTable
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C

/-- If the only invertible simple is the tensor unit and the dimension
field is cubic, the fusion table is the level-four adjoint SU(3) table. -/
theorem perfect_cubic (rank : Fintype.card (SimpleClass C) = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ K = 3) :
    Relabels (categoryRule ℂ C) (table .adjointSU3Level4) := by
  obtain ⟨p,hs,hp⟩ := pu.existsUnique_positivePivot.exists
  obtain ⟨P⟩ := Cubic.Case.nonempty rank pu perfect deg
  obtain ⟨w,m⟩ := Cubic.minimal P.F rank pu perfect deg
  let := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let := fusionCategory_center ℂ (Cover C)
  let := SimpleClass.fintype ℂ (Center (Cover C))
  let r := ribbonCenterOfSpherical ℂ (coverPivotal C) (coverPivotal_spherical C)
  let : NeZero (ribbonTwistLevel r) := ⟨(ribbonTwistLevel_pos r).ne'⟩
  apply P.reconstruct m
  refine P.projected p hs hp (dimensionGaloisQuotient C)
    (dimensionGaloisQuotient_surjective C) (dimensionGaloisQuotient_apply C)
    (perron_joint_bound p hs hp _ (dimensionGaloisQuotient_apply C) P.F.character)
    (P.indicator p hs hp ?_) m
  have lo := (perron_trace_bounds p hs hp).2
  rw [P.F.sum_re,P.F.sum_re,deg,rank] at lo
  norm_num at lo ⊢
  linarith

end CatLib.RankFive
