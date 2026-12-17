/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:39:56 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SquaredTwistMoments
public import CatLib.FusionCategory.Sphericalization.SignIndicators

/-! # The alternating unsquared central moments for a full signed field -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- The difference of the normalized induction traces of the two lifts. -/
def liftIndicatorDifference (n : ℕ) (i : SimpleClass C) : ℂ :=
  let p := coverPivotal sd
  let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
  let D := ∑ j : SimpleClass (Cover sd), pivotalDimension ℂ p j.rep ^ 2
  let v (s : Bool) := inductionTwistTrace r ((simpleClasses sd) (s,i)) n / D
  v false - v true

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center (Cover sd)))] in
theorem liftIndicatorDifference_mem (n : ℕ) (i : SimpleClass C) :
    liftIndicatorDifference sd n i ∈ indicatorValueField ℂ n := by
  let p := coverPivotal sd
  let h := coverPivotal_spherical sd
  let r := ribbonCenterOfSpherical ℂ p h
  exact (indicatorValueField ℂ n).sub_mem
    (normalized_inductionTwist_mem p h r (centerBraidingTwist_induced p) _ n)
    (normalized_inductionTwist_mem p h r (centerBraidingTwist_induced p) _ n)

omit [Fintype (SimpleClass C)] in
theorem liftIndicatorDifference_unit (n : ℕ) :
    liftIndicatorDifference sd n (fusionUnitClass ℂ) = if Even n then 2 else 1 := by
  let p := coverPivotal sd
  let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
  let D := ∑ j : SimpleClass (Cover sd), pivotalDimension ℂ p j.rep ^ 2
  let u := fusionUnitClass (C := C) ℂ
  have iso := signedObjectIso sd false u ≪≫ positiveUnitIso sd
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  have plus : (simpleClasses sd) (false,u) = fusionUnitClass ℂ := by
    change _ = SimpleClass.of (𝟙_ (Cover sd))
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  change inductionTwistTrace r ((simpleClasses sd) (false,u)) n / D -
    inductionTwistTrace r ((simpleClasses sd) (true,u)) n / D = _
  rw [plus,inductionTwistTrace_unit p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p),
    div_self (sphericalGlobalDimension_ne_zero p (coverPivotal_spherical sd))]
  by_cases ev : Even n
  · rw [ite_eq_left ev]
    obtain ⟨k,hk⟩ := ev
    rw [show n=2*k by omega]
    have eq := normalizedInductionTrace_sign sd k
    change inductionTwistTrace r ((simpleClasses sd) (true,u)) (2*k)/D = -1 at eq
    rw [eq]
    norm_num
  · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp ev
    rw [ite_eq_right ev,hk,inductionTwistTrace_sign_odd]
    simp

/-- Before Galois averaging, the ordinary twist moment is a sum of the
two-lift indicator differences against the signed dimension row. -/
theorem unsquared_center_moment (n : ℕ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    ∑ b, centerWeight p b * twistScalar ℂ r b ^ n =
      (∑ j, (positiveLiftDimension sd j / signedSquaredDimension sd) * liftIndicatorDifference sd n j)/2 := by
  intro p r
  let D := ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep ^ 2
  have gs := center_gaussSum_pow p r (centerBraidingTwist_induced p) n
  simp_rw [centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)] at gs
  calc
    _ = ∑ i : SimpleClass (Cover sd), (pivotalDimension ℂ p i.rep / D) * (inductionTwistTrace r i n / D) := by
      unfold centerWeight
      conv_lhs => simp only [div_pow,div_mul_eq_mul_div,←Finset.sum_div]
      conv_rhs => simp only [div_mul_div_comm,←pow_two,←Finset.sum_div]
      rw [gs]
    _ = _ := by
      rw [← (simpleClasses sd).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [D,p,dimension_signed_simple,Bool.false_eq_true,ite_false,ite_true,cover_dimension_eq_twice,
        liftIndicatorDifference,div_eq_mul_inv,_root_.mul_inv_rev]
      ring

/-- At each order whose indicator field the chosen lifts fix, only the
unit and its negative lift survive the field trace. -/
theorem unsquared_moment_of_fixed_indicators (n : ℕ) (τ : SimpleClass C → (ℂ ≃ₐ[ℚ] ℂ))
    (col : ∀ j, ∑ i, τ i (positiveLiftDimension sd j / signedSquaredDimension sd) =
      if j=fusionUnitClass ℂ then 1 else 0)
    (fixed : ∀ i z, z ∈ indicatorValueField ℂ n → τ i z = z) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    ∑ i, τ i (∑ b, centerWeight (coverPivotal sd) b * twistScalar ℂ r b ^ n) =
      if Even n then 1 else 1/2 := by
  intro r
  rw [unsquared_center_moment]
  let A (j : SimpleClass C) := positiveLiftDimension sd j / signedSquaredDimension sd
  change (∑ i, τ i ((∑ j, A j * liftIndicatorDifference sd n j) / 2)) = _
  have column (j) : ∑ i, τ i (A j) = if j=fusionUnitClass ℂ then 1 else 0 := col j
  simp only [map_div₀,map_ofNat,map_sum,map_mul,←Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [fun i j => fixed i _ (liftIndicatorDifference_mem sd n j),←Finset.sum_mul,column]
  simp [ite_mul,liftIndicatorDifference_unit]
  split <;> norm_num

end CatLib.SelfDualSphericalization
