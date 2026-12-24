/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:03:53 +08:00
-/
module

public import CatLib.Modular.HigherGaussSum
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Norms of higher Gauss sums via the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category* A] [FusionCategory ℂ A] [BraidedCategory A]
  [Fintype (SimpleClass A)] (r : RibbonStructure A) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass A
local notation "g" => higherGaussSum r
local notation "d" => ribbonSimpleDimension r
local notation "P" => r.toBraidingTwist.toPivotal
include hm

theorem higherGaussSum_mul_conj [IsFusionCategory ℂ (Center A)]
    [Fintype (SimpleClass (Center A))] (n : ℕ) :
    g n * conj (g n) = higherGaussSum (ribbonCenterOfSpherical ℂ (P) r.isSpherical) n := by
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  let hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have compat (X : A) : r.θ.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X := rfl
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  let e := braidedPairEquiv r p hs sep u hu
  have dim (i j : L) : ribbonSimpleDimension u (braidedPairLabel r sep (i,j)) = d i * d j := by
    let iso := (Center.forget A).mapIso (braidedPairLabelRepIso r sep i j)
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension u, centerDimension_eq_pivotalDimension p u hu]
    have h := congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := A)).symm (pivotalDimension_iso p iso)
    change pivotalDimension ℂ p (braidedPairLabel r sep (i,j)).rep.1 =
      pivotalDimension ℂ p (i.rep ⊗ j.rep) at h
    rw [h, pivotalDimension_tensor]
  calc
    _ = higherGaussSum u n := by
      unfold higherGaussSum
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [e]
      rw [braidedPairEquiv_apply, braidedPairLabel_twist r p compat sep u hu, dim,
        map_mul, map_pow, map_pow, ribbonSimpleDimension_real, ← Complex.inv_eq_conj (ribbonTwist_norm_one r j)]
      ring

theorem secondGaussSum_norm :
    g 2 * conj (g 2) = (∑ i : L, d i ^ 2) *
      ∑ i : L, d i * secondIndicator (P) i.rep := by
  let := fusionCategory_center ℂ A
  let := SimpleClass.fintype ℂ (Center A)
  let u := ribbonCenterOfSpherical ℂ (P) r.isSpherical
  have hu : CenterTwistInducedBy (P) u.toBraidingTwist := centerBraidingTwist_induced (P)
  rw [higherGaussSum_mul_conj r hm]
  change higherGaussSum u 2 = _
  unfold higherGaussSum
  simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimension u]
  rw [center_gaussSum_pow (P) u hu,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : inductionTwistTrace u i 2 = (∑ j : L, d j ^ 2) * secondIndicator (P) i.rep :=
    induction_twistSquare_trace (P) r.isSpherical u hu i.rep
  rw [e, mul_left_comm]

theorem secondGaussSum_divisibility :
    ∃ w : ℂ, IsIntegral ℤ w ∧ g 2 * conj (g 2) = (∑ i : L, d i ^ 2) * w := by
  refine ⟨_,?_,secondGaussSum_norm r hm⟩
  apply IsIntegral.sum
  intro i _
  refine (pivotalDimension_isIntegral ℂ (P) i.rep).mul ?_
  rcases secondIndicator_simple (P) i.rep with e|e|e <;> rw [e] <;>
    first | exact isIntegral_zero | exact isIntegral_one | exact isIntegral_one.neg

end CatLib.FusionCenter
