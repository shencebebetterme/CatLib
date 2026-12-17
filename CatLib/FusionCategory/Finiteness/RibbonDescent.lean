/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:47:49 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.TwistDescent
public import CatLib.FusionCategory.Dimension.BurnsideTransfer
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Dimension.BurnsideLink
public import CatLib.FusionCategory.FusionCategoryIntegrality

/-! # Positive ribbon dimensions in characteristic zero

For a weakly integral braided fusion category, we choose square roots
in a common field which are positive in the complex realization. The
twist scalar is the quotient of the chosen dimension by the Drinfeld
dimension. This gives a twist whose pivotal dimension is invariant
under duality, and hence a ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [IsAlgClosed k] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory ℂ D]

omit [IsAlgClosed k] in
theorem BraidingTwist.pivotal_eq_mul_drinfeld (b : BraidingTwist C)
    (X : C) (z : k) (hz : b.θ.hom.app X = z • 𝟙 X) :
    pivotalDimension k b.toPivotal X = z * drinfeldDimension k X := by
  change quantumDimension k (b.θ.hom.app X ≫ (drinfeldIso X).hom) = _
  rw [hz]
  change quantumDimension k ((z • 𝟙 X) ≫ (drinfeldIso X).hom) = _
  rw [Linear.smul_comp,Category.id_comp]
  exact (quantumDimensionLinear k X).map_smul z (drinfeldIso X).hom

namespace CommonBraidedForm
variable (r : CommonBraidedForm k ℂ C D)

/-- Lift the positive square roots from the complex realization. -/
theorem exists_lift_fpDim (w : IsWeaklyIntegralFusion (C := C) k) (i : SimpleClass C) :
    ∃ d : r.K, r.right.field d = (fusionFPDim k i.rep : ℂ) := by
  obtain ⟨n,_,hn⟩ := w.simple_fpDim_sqrt k i.rep
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (n : r.K) zero_lt_two
  have h : r.right.field d ^ 2 = (fusionFPDim k i.rep : ℂ) ^ 2 := by
    rw [← map_pow,hd,map_natCast,hn,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with eq | eq
  · exact ⟨d,eq⟩
  · exact ⟨-d,by rw [map_neg,eq,neg_neg]⟩

theorem descend_positive_twist (s : RibbonStructure D) (hs : PositiveRibbon s)
    (d : SimpleClass C → r.K) (hd : ∀ i, r.right.field (d i) = (fusionFPDim k i.rep : ℂ)) :
    ∃ b : BraidingTwist C, ∀ i : SimpleClass C,
      pivotalDimension k b.toPivotal i.rep = r.left.field (d i) := by
  let δ (i : SimpleClass C) := drinfeldDimension r.K (r.lift i)
  have nz (i) : δ i ≠ 0 := by
    let := r.lift_simple i
    exact simple_quantumDimension_ne_zero r.K (drinfeldIso _)
  have pos (i) : d i ≠ 0 := by
    intro h
    have e := hd i
    rw [h,map_zero] at e
    exact (fusionFPDim_rep_pos k i).ne (by exact_mod_cast e)
  let t (i) := Units.mk0 (d i / δ i) (div_ne_zero (pos i) (nz i))
  have twist (i) : r.right.field (t i : r.K) = twistScalar ℂ s (r.labels i) := by
    have eq : drinfeldDimension ℂ (r.labels i).rep = r.right.field (δ i) :=
      (quantumDimension_conjugate ℂ (r.rightIso i) _ _
        (drinfeldIso_natural (r.rightIso i).hom)).trans (r.right.drinfeld_map _)
    change r.right.field (d i / δ i) = _
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ r.right.field.injective).mpr (nz i)),
      ← eq,← BraidingTwist.pivotal_eq_mul_drinfeld s.toBraidingTwist _ _
        (twistScalar_smul_id ℂ s _).symm, hd, r.fpDim]
    exact (hs _).symm
  obtain ⟨b,hb⟩ := r.descend_twist s t twist
  refine ⟨b,fun i => ?_⟩
  have eq : drinfeldDimension k i.rep = r.left.field (δ i) :=
    (quantumDimension_conjugate k (r.leftIso i) _ _
      (drinfeldIso_natural (r.leftIso i).hom)).trans (r.left.drinfeld_map _)
  rw [b.pivotal_eq_mul_drinfeld _ _ (hb i),eq,← map_mul]
  exact congrArg r.left.field (div_mul_cancel₀ _ (nz i))

theorem ribbon_of_lift (w : IsWeaklyIntegralFusion (C := C) k)
    (d : SimpleClass C → r.K) (hd : ∀ i, r.right.field (d i) = (fusionFPDim k i.rep : ℂ)) :
    ∃ s : RibbonStructure C, ∀ i : SimpleClass C,
      ribbonTrace k s i.rep (𝟙 _) = r.left.field (d i) := by
  have w' : IsWeaklyIntegralFusion (C := D) ℂ := by
    obtain ⟨z,h⟩ := w
    exact ⟨z,r.globalFPDim.symm.trans h⟩
  let := SimpleClass.fintype ℂ D
  obtain ⟨s,hs⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w')
  obtain ⟨b,hb⟩ := r.descend_positive_twist s hs d hd
  have ribbon : b.IsRibbon := by
    let := SimpleClass.fintype k C
    apply (BraidingTwist.isSpherical_iff_isRibbon k b).mp
    intro X
    apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
    change pivotalDimension k b.toPivotal X = pivotalDimension k b.toPivotal (Xᘁ : C)
    rw [pivotalDimension_sum_simples,pivotalDimension_dual_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    let := simple_rightDual k i.rep
    let j := SimpleClass.of (i.repᘁ : C)
    have eq : pivotalDimension k b.toPivotal j.rep = pivotalDimension k b.toPivotal (i.repᘁ : C) :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
        (pivotalDimension_iso b.toPivotal (SimpleClass.repOfIso (i.repᘁ : C)))
    have same : fusionFPDim k j.rep = fusionFPDim k i.rep :=
      (fusionFPDim_iso k (SimpleClass.repOfIso (i.repᘁ : C))).trans (fusionFPDim_dual_rep k i)
    rw [← eq,hb,hb]
    exact congrArg r.left.field (r.right.field.injective (by rw [hd,hd,same]))
  exact ⟨⟨b,ribbon⟩,fun i => (ribbonTrace_id_eq_pivotalDimension k _ _).trans (hb i)⟩

end CommonBraidedForm
end CatLib
