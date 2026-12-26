/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:05:05 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Charge
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.Modular.MugerCriterion

/-! # Positive ribbons and invariance of the central charge

A pseudo-unitary category admits a positive spherical pivot. In the braided case this
gives the canonical positive ribbon structure. A braided equivalence preserves the
phase. A decomposition `Z(B) ≃ X ⊠ Yʳᵉᵛ` over a pseudo-unitary `B` identifies the
phases of `X` and `Y` without any compatibility hypotheses on the embedding twists.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter
section
variable {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]

/-- The canonical positivity condition on a ribbon is available precisely in the
pseudo-unitary case. -/
theorem pseudoUnitary_iff_positiveRibbon :
    IsPseudoUnitary C ↔ ∃ r : RibbonStructure C, PositiveRibbon r := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  constructor
  · intro pu
    obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
    let r := ribbonOfSphericalPivot ℂ p hs
    refine ⟨r,(positiveRibbon_iff _).mpr fun i => ?_⟩
    obtain ⟨a,pos,dim⟩ := h i
    refine ⟨a,pos,?_⟩
    change quantumDimension ℂ ((p.iso.hom.app i.rep ≫ (drinfeldIso i.rep).inv) ≫
      (drinfeldIso i.rep).hom) = _
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (show quantumDimension ℂ (p.iso.hom.app i.rep) = _ from dim)
  · rintro ⟨r,h⟩
    apply PivotalStructure.isPseudoUnitary_of_positive _ r.isSpherical
    exact (positiveRibbon_iff r).mp h

variable {r : RibbonStructure C} {s : RibbonStructure D}

/-- The positive ribbon twist, when it exists, is unique. -/
theorem PositiveRibbon.unique_twist {s : RibbonStructure C} (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    r.θ = s.θ := by
  apply Iso.ext
  exact NatTrans.ext (funext fun X => hr.map_app hs (𝟭 C) (.id _) X)

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

/-- Braided equivalence preserves the twists and dimensions of positive
ribbons. This applies to arbitrary functions of the two simple scalars. -/
theorem PositiveRibbon.sum_twist_dimension_eq (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (E : LinearBraidedEquivalence ℂ C D) {M : Type*} [AddCommMonoid M] (g : ℂ → ℂ → M) :
    (∑ i : SimpleClass C, g (twistScalar ℂ r i) (ribbonSimpleDimension r i)) =
      ∑ j : SimpleClass D, g (twistScalar ℂ s j) (ribbonSimpleDimension s j) := by
  let e := SimpleClass.equivOfEquivalence E.equiv
  let F := E.equiv.functor
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f : (e i).rep ≅ F.obj i.rep := SimpleClass.mapRepIso F i
  rw [twistScalar_of_iso s (e i) f (hr.map_twist hs F E.equiv.fullyFaithfulFunctor i),
    hr i, hs (e i), fusionFPDim_iso ℂ f, fusionFPDim_map ℂ F
      (fun U V => (Functor.Monoidal.μIso F U V).symm) (Functor.Monoidal.εIso F).symm]

theorem PositiveRibbon.integerGaussSum_eq (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (E : LinearBraidedEquivalence ℂ C D) (n : ℤ) : integerGaussSum r n = integerGaussSum s n :=
  hr.sum_twist_dimension_eq hs E (fun t d => d ^ 2 * t ^ n)

theorem PositiveRibbon.higherCentralCharge_eq (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (E : LinearBraidedEquivalence ℂ C D) (n : ℤ) :
    higherCentralCharge r n = higherCentralCharge s n := by
  unfold higherCentralCharge
  rw [hr.integerGaussSum_eq hs E]

/-- The positive Gauss sum is invariant under linear braided equivalence. -/
theorem PositiveRibbon.gaussSum_eq (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (E : LinearBraidedEquivalence ℂ C D) : ribbonGaussSum r = ribbonGaussSum s :=
  hr.sum_twist_dimension_eq hs E (fun t d => t * d ^ 2)

theorem PositiveRibbon.charge_eq (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (E : LinearBraidedEquivalence ℂ C D) : multiplicativeCentralCharge r = multiplicativeCentralCharge s := by
  rw [multiplicativeCentralCharge, multiplicativeCentralCharge, hr.gaussSum_eq hs E]

end

/-- In a pseudo-unitary center the positive ribbon has phase one. -/
theorem exists_positive_center_ribbon {B : Type*} [Category* B] [FusionCategory ℂ B]
    (pu : IsPseudoUnitary B) [Fintype (SimpleClass (Center B))] :
    letI := FusionCategory.center ℂ B
    letI := BraidedFusionCategory.ofExisting ℂ (Center B)
    ∃ t : RibbonStructure (Center B), PositiveRibbon t ∧ multiplicativeCentralCharge t = 1 := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  let t := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p t.toBraidingTwist := centerBraidingTwist_induced p
  refine ⟨t,fun i => ?_,center_centralCharge p hs t ht⟩
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, centerDimension_eq_pivotalDimension p t ht,
    ← fpDim_center_underlying, pivotalDimension_sum_simples, fusionFPDim_sum_simples, Complex.ofReal_sum]
  simp only [p.dimension_eq_fpDim_of_positive h,Complex.ofReal_mul,Complex.ofReal_natCast]

end FusionCenter

namespace Witt
variable {X Y : Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

/-- The single-center criterion for Witt equivalence gives equality of the positive
central charges whenever the witness fusion category is pseudo-unitary. -/
theorem charge_eq_of_center_product {B : Type 1} [Category.{0} B] [FusionCategory ℂ B]
    (pu : IsPseudoUnitary B) (w : Product X Y.reverse (center ℂ B))
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    multiplicativeCentralCharge r = multiplicativeCentralCharge s := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center B)
  let := Fintype.ofFinite (SimpleClass (Center B))
  obtain ⟨t,ht,one⟩ := exists_positive_center_ribbon pu
  have h := charge_mul_conj w hr hs ht
  have norm := multiplicativeCentralCharge_norm s (s.isModular_iff_isMugerNondegenerate.mpr Y.nd)
  rw [one, ← Complex.inv_eq_conj norm] at h
  exact (mul_inv_eq_one₀ (norm_ne_zero_iff.mp (by rw [norm]; norm_num))).mp h.symm

end Witt
end CatLib
