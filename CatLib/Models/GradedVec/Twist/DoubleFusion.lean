/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:06:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.FusionCategory.Equivalence
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.Models.GradedVec.Twist.DoubleSimpleClasses
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Braided.Fusion

/-! # Fusion and Frobenius–Perron dimensions for the DPR double

The braided equivalence with the center equips the given tensor product on
right modules with a fusion structure. Forgetting to Vec_G^ω preserves FP
dimensions, so they can be computed on the underlying vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The braided fusion structure on Z(Vec_G^ω) uses the canonical center duals. -/
@[instance_reducible] def TwistedGradedVec.braidedFusionCenter :
    BraidedFusionCategory k (Center (TwistedGradedVec ω h)) := by
  let := FusionCategory.center k (TwistedGradedVec ω h)
  exact BraidedFusionCategory.ofExisting k _

namespace TwistedDouble

/-- The braided equivalence identifying graded central objects with right
modules over the twisted double, bundled with linearity. -/
def centerComparison : LinearBraidedEquivalence k (Center (TwistedGradedVec ω h)) (Rep h n) where
  equiv := braidedCenterEquivalence h n
  additive := Functor.additive_of_preserves_binary_products _

/-- In characteristic zero over an algebraically closed field, the tensor category
of finite right modules over D^ω(G) is fusion. -/
instance repFusion : FusionCategory k (Rep h n) := by
  let := FusionCategory.center k (TwistedGradedVec ω h)
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  exact FusionCategory.ofMonoidalEquivalence k e

instance repRigid : RigidCategory (Rep h n) := (repFusion h n).rigid

/-- Use the canonical braiding and the transported rigid structure. -/
abbrev braidedFusionRep : BraidedFusionCategory k (Rep h n) :=
  BraidedFusionCategory.ofExisting k _

/-- The global Frobenius–Perron dimension is FPdim Repᵣ(D^ω(G)) = |G|². -/
theorem globalFPDim : fusionGlobalFPDim (C := Rep h n) k = (Fintype.card G : ℝ) ^ 2 := by
  let := FusionCategory.center k (TwistedGradedVec ω h)
  let e := (braidedCenterEquivalence h n).symm
  let : e.functor.Additive := centerInverseAdditive h n
  let : e.functor.Linear k := centerInverseLinear h n
  exact (fusionGlobalFPDim_equivalence k e).trans
    ((globalFPDim_center k (C := TwistedGradedVec ω h)).trans
      (congrArg (· ^ 2) (TwistedGradedVec.globalFPDim h)))

/-- FPdim M = ∑_g dim M p_g = dim M for every finite right module. -/
theorem fpDim_eq_finrank (M : Rep h n) :
    fusionFPDim k M = (Module.finrank k (underlying h n M) : ℝ) := by
  let := FusionCategory.center k (TwistedGradedVec ω h)
  let F := (braidedCenterEquivalence h n).inverse
  rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, ← fpDim_center_underlying (k := k) (F.obj M),
    TwistedGradedVec.fpDim_eq_sum,
    finrank_eq_sum_flux (moduleRepresentation h n (asRightModule M)), Nat.cast_sum]
  rfl

/-- For the simple with label ([g],π), FPdim Ind π = |[g]| dim π. -/
theorem fpDim_simpleModule {g : G} (P : ProjectiveIrrep (centralizerMultiplier ω g)) :
    fusionFPDim k (simpleModule h n P) =
      (Nat.card (conjugatesOf g) : ℝ) * Module.finrank k P.space := by
  have := P.irreducible.1
  rw [fpDim_eq_finrank]
  exact (congrArg (Nat.cast : ℕ → ℝ) ((ConjugacySection.choose g).finrank_induced P.action h n)).trans
    (Nat.cast_mul _ _)

/-- The underlying vector space realizes the Perron dimension by an integer. -/
theorem integral : IsIntegralFusion (C := Rep h n) k := by
  intro M
  refine ⟨(Module.finrank k (underlying h n M) : ℤ), ?_⟩
  rw [fpDim_eq_finrank, Int.cast_natCast]

end TwistedDouble
end CatLib
