/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:45:22 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntegralSimpleRibbon
public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.Modular.AlgebraicGaussSums

/-! # Comparing Gauss sums over a common field of definition

Once the simple dimensions are fixed the twist is the dimension divided
by the Drinfeld dimension. For integral categories the canonical choice
of dimensions therefore gives compatible Gauss sums in every realization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k l K : Type} [Field k] [Field l] [Field K]
    [IsAlgClosed k] [IsAlgClosed l] [IsAlgClosed K]
    {B C D : Type 1} [Category.{0} B] [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] [BraidedFusionCategory l D]

/-- The canonical normalization in the integral case. -/
def IntegralPerronRibbon (k : Type) [Field k] [IsAlgClosed k] {C : Type 1} [Category.{0} C]
    [BraidedFusionCategory k C] (s : RibbonStructure C) : Prop :=
  ∀ i : SimpleClass C, ∃ n : ℕ,
    fusionFPDim k i.rep = n ∧ ribbonSimpleDimensionOver k s i = n

theorem IsIntegralFusion.perronRibbon [CharZero k] (h : IsIntegralFusion (C := C) k) :
    ∃ s : RibbonStructure C, IntegralPerronRibbon k s := by
  obtain ⟨s,hs⟩ := (h.isWeaklyIntegral k).ribbon_integral_simples
  refine ⟨s,fun i => ?_⟩
  obtain ⟨n,_,e⟩ := h.exists_pos_nat i
  exact ⟨n,e,(ribbonTrace_id_eq_ribbonSimpleDimensionOver k s i).symm.trans (hs i n e)⟩

theorem FusionCenter.PositiveRibbon.integralPerron {A : Type 1} [Category.{0} A] [BraidedFusionCategory ℂ A]
    {s : RibbonStructure A} (hs : PositiveRibbon s) (h : IsIntegralFusion (C := A) ℂ) :
    IntegralPerronRibbon ℂ s := by
  intro i
  obtain ⟨n,_,e⟩ := h.exists_pos_nat i
  exact ⟨n,e,by simpa [e] using hs i⟩

theorem BraidedBaseChange.gauss_term (a : BraidedBaseChange K k B C)
    (s : RibbonStructure C) (i : SimpleClass C) {X : B} [Simple X]
    (e : i.rep ≅ a.F.obj X) (n : ℕ) (d : ribbonSimpleDimensionOver k s i = n) :
    a.field ((n : K) / drinfeldDimension K X * (n : K) ^ 2) =
      twistScalar k s i * ribbonSimpleDimensionOver k s i ^ 2 := by
  have nz : drinfeldDimension K X ≠ 0 := simple_quantumDimension_ne_zero K (drinfeldIso _)
  have eq : drinfeldDimension k i.rep = a.field (drinfeldDimension K X) :=
    (quantumDimension_conjugate k e _ _ (drinfeldIso_natural e.hom)).trans (a.drinfeld_map _)
  rw [map_mul,map_div₀,map_pow,map_natCast,d]
  congr 1
  rw [div_eq_iff ((map_ne_zero_iff _ a.field.injective).mpr nz),← eq,
    ← BraidingTwist.pivotal_eq_mul_drinfeld s.toBraidingTwist _ _
      (twistScalar_smul_id k s _).symm]
  exact d.symm

namespace CommonBraidedForm
variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (r : CommonBraidedForm k l C D)

include r in
theorem gauss_nat_iff {s : RibbonStructure C} {t : RibbonStructure D}
    (hs : IntegralPerronRibbon k s) (ht : IntegralPerronRibbon l t) (m : ℕ) :
    positiveGaussSum k s = m ↔ positiveGaussSum l t = m := by
  choose n hn dn using hs
  let g := ∑ i : SimpleClass C,
    (n i : r.K) / drinfeldDimension r.K (r.lift i) * (n i : r.K) ^ 2
  have a : r.left.field g = positiveGaussSum k s := by
    unfold g
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let := r.lift_simple i
    exact r.left.gauss_term s i (r.leftIso i) _ (dn i)
  have b : r.right.field g = positiveGaussSum l t := by
    unfold g
    rw [map_sum]
    apply Fintype.sum_equiv r.labels
    intro i
    let := r.lift_simple i
    obtain ⟨v,hv,dv⟩ := ht (r.labels i)
    have e : n i = v := by exact_mod_cast ((hn i).symm.trans ((r.fpDim i).trans hv))
    exact r.right.gauss_term t _ (r.rightIso i) _ (e.symm ▸ dv)
  rw [← a,← b,← map_natCast r.left.field m,← map_natCast r.right.field m,
    r.left.field.injective.eq_iff,r.right.field.injective.eq_iff]

end CommonBraidedForm
end CatLib
