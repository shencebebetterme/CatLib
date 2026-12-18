/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:09:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Center.Trace

/-! # Transport of the induction formula along a braided equivalence of centers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]

/-- Compute the rotation traces of the Morita partner from the original
center. The same spherical structure works for all objects and powers. -/
theorem morita_rotation (E : LinearBraidedEquivalence ℂ (Center C) (Center D))
    (p : PivotalStructure C) (hp : p.IsSpherical) :
    letI := FusionCategory.center ℂ C
    letI := BraidedFusionCategory.ofExisting ℂ (Center C)
    let r := ribbonCenterOfSpherical ℂ p hp
    PositiveRibbon r → ∃ (q : PivotalStructure D), q.IsSpherical ∧ ∀ (M : D) (l : ℕ),
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) *
        LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
      ∑ i : SimpleClass (Center C), (Module.finrank ℂ ((E.equiv.functor.obj i.rep).1 ⟶ M) : ℂ) *
        twistScalar ℂ r i ^ (l+1) * ribbonTrace ℂ r i.rep (𝟙 _) := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (Center D)
  intro r hr
  let a := simpleDoubleDualIso (C := C) ℂ
  have pu : IsPseudoUnitary C := ⟨a,categoricalDim_of_positive_center C a hr⟩
  obtain ⟨q,hq,hs⟩ := exists_positive_center_pivot (pseudoUnitary_of_centers E pu)
  refine ⟨q,hq,fun M l => ?_⟩
  let s := ribbonCenterOfSpherical ℂ q hq
  let e := SimpleClass.equivOfEquivalence E.equiv
  rw [spherical_sum_eq_of_centers E p q hp hq,
    ← induction_twist_trace_rotation q hq s (centerBraidingTwist_induced q) M l,
    ribbonTrace_twist_pow, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F := E.equiv.functor
  let f : (e i).rep ≅ F.obj i.rep := SimpleClass.mapRepIso F i
  have tw : twistScalar ℂ s (e i) = twistScalar ℂ r i := hr.twist_map hs E i
  have dim : ribbonTrace ℂ s (e i).rep (𝟙 _) = ribbonTrace ℂ r i.rep (𝟙 _) := by
    rw [hs.dimension_eq_fpDim, hr.dimension_eq_fpDim, fusionFPDim_iso ℂ f,
      fusionFPDim_map ℂ F (fun U V => (Functor.Monoidal.μIso F U V).symm)
        (Functor.Monoidal.εIso F).symm]
  let adj := adjointHomLinearEquiv ℂ (inductionAdjunction (C:=D) ℂ).2 (e i).rep M
  erw [tw, dim, adj.finrank_eq, (Linear.homCongr ℂ ((Center.forget D).mapIso f)
    (Iso.refl M)).finrank_eq]
  rfl

end CatLib.FusionCenter
