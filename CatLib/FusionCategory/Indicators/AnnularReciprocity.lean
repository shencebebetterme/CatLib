/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:56:37 +08:00
-/
module

public import CatLib.FusionCategory.Center.AnnularTransferSpectrum
public import CatLib.FusionCategory.Indicators.AnnularOppositeCut
public import CatLib.FusionCategory.Indicators.AnnularWindingPowers

/-! # Reciprocity for tests on central induction

The two annular cuts of a test between ordinary objects are related by the
normalized Hopf matrix. The right-hand closure of the order-preserving word
test computes the negative winding of the generalized indicator.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ j : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep j) ^ 2

include hs ht in
/-- The normalized Hopf matrix converts the traces of all right test
closures into the single opposite closure with the dual external color. -/
theorem annular_trace_reciprocity {V X : C} (K : X ⊗ V ⟶ V ⊗ X) (i : L) :
    ∑ b : L, centerNormalizedS p r i b * LinearMap.trace ℂ _ (annularTransferLinear ℂ p K b.rep) =
      LinearMap.trace ℂ _ (annularTransferLeftLinear p K (i.repᘁ : Center C)) := by
  let W := i.rep
  let Z := centralInductionObj ℂ V
  let F := endFamilyComponent (inductionEndEquiv ℂ V V
    (endCounitSection ℂ V ≫ (monodromyLoop p Z W).f)) X
  let U := endFamilyComponent (unitFamily ℂ V) (W.1 ⊗ X)
  let t := LinearMap.trace ℂ _ (annularTransferLeftLinear p K (Wᘁ : Center C))
  have geom : pivotalEndTrace p (F ≫ K) = t • 𝟙 (𝟙_ C) := by
    calc
      _ = pivotalEndTrace p (U ≫ centralTest W K) := by
        dsimp only [F]
        rw [monodromyLoop_unitFamily]
        exact trace_monodromy_coefficient p W U K
      _ = _ := annular_opposite_cut p hs W K
  have s : quantumDimension ℂ ((F ≫ K) ≫ p.iso.hom.app (V ⊗ X)) = t := by
    apply (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).injective
    rw [quantumDimension, AlgEquiv.apply_symm_apply]
    apply End.ext
    change pivotalEndTrace p (F ≫ K) = (algebraMap ℂ (End (𝟙_ C)) t).asHom
    simpa [Algebra.algebraMap_eq_smul_one] using geom
  have total := induction_loop_annularTransfer_trace p hs r ht V X K W
  dsimp only at total
  rw [induction_loop_annularTransfer_spectrum p r ht V X K i] at total
  change _ = D * quantumDimension ℂ ((F ≫ K) ≫ p.iso.hom.app (V ⊗ X)) at total
  rw [s] at total
  change _ = t
  calc
    _ = (∑ b : L, r.sMatrix ℂ i b * LinearMap.trace ℂ _ (annularTransferLinear ℂ p K b.rep)) / D := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      change (r.sMatrix ℂ i b / D) * _ = _ / D
      ring
    _ = _ := by rw [total,mul_div_cancel_left₀ _ (sphericalGlobalDimension_ne_zero p hs)]

include hs ht in
/-- The negative winding in degree `m+1` is related to the opposite closure
of the same cut on the word of length `l+1`. -/
theorem annular_word_trace_reciprocity (T : C) (m l : ℕ) (i : L) :
    ∑ b : L, centerNormalizedS p r i b * generalizedIndicator p r ht b T m (-((l+1:ℕ):ℤ)) =
      LinearMap.trace ℂ _ (annularTransferLeftLinear p (wordAnnularTest T (l+1) (m+1)) (i.repᘁ : Center C)) := by
  rw [← annular_trace_reciprocity p hs r ht]
  apply Finset.sum_congr rfl
  intro b _
  rw [annularTransfer_word_pow p r ht]
  simp only [generalizedIndicator,zpow_neg,zpow_natCast,← inv_pow,Units.val_pow_eq_pow_val]
  rfl

end CatLib.FusionCenter
