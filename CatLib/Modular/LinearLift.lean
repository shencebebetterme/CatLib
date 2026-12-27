/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TensorCat/ModularLift.lean.
-/
module

public import CatLib.Modular.Group.LiftCongruence
public import CatLib.Modular.Data.LinearLift
public import CatLib.Modular.CyclotomicRibbon
public import CatLib.Modular.RibbonLevelField
public import CatLib.NumberTheory.IndicatorRoots

/-! # Linear lifts of the projective ribbon action

We use the unnormalized Hopf link and inverse diagonal twist throughout.
In this convention the cubic relation involves the negative Gauss sum.
No change of basis or conjugation of the modular group is required.
-/

public section
namespace CatLib.FusionCenter
open CategoryTheory Matrix ModularGroup
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
local notation "I" => SimpleClass C
local notation "t" => twistScalar k r
local notation "N" => ribbonTwistLevelOver k r
local notation "R" => ribbonProjectiveRepresentationOver k r hm
local notation "τ₊" => positiveGaussSum k r
local notation "τ₋" => negativeGaussSum k r

variable (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver k r hm)
local notation "n" => orderOf (ρ T)

include hρ

/-- Projectivizing a lift recovers exactly the twist period. -/
theorem ribbon_linearLift_level_dvd : N ∣ n := by
  rw [← projectiveTranslationOrder k r hm]
  exact projective_order_dvd_order ρ hρ

/-- Scalars on the two generators, including the anomaly relation. -/
theorem ribbon_linearLift_scalars :
    ∃ x y : k, (ρ S : Matrix I I k) = x • r.sMatrix k ∧
      (ρ T : Matrix I I k) = y • diagonal (fun i => (t i)⁻¹) ∧
      x * y ^ 3 * τ₋ = 1 ∧ y ^ 12 = (τ₊ / τ₋) ^ 2 := by
  have : Nonempty I := ⟨fusionUnitClass (C := C) k⟩
  have scalar (g : SL(2, ℤ)) (A : GL I k) (h : R g = ProjGenLinGroup.mk A) :
      ∃ x : k, (ρ g : Matrix I I k) = x • (A : Matrix I I k) := by
    have hA : ProjGenLinGroup.mk A = ProjGenLinGroup.mk (ρ g) :=
      h.symm.trans (DFunLike.congr_fun hρ.symm g)
    obtain ⟨x, hx⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hA
    refine ⟨x, ?_⟩
    rw [← hx, (scalar_commute x A).symm.eq, ← units_smul_eq]
    rfl
  obtain ⟨x, hx⟩ := scalar S _ (ribbonProjectiveRepresentationOver_S k r hm)
  obtain ⟨y, hy⟩ := scalar T _ (ribbonProjectiveRepresentationOver_T k r hm)
  have cube := sMatrix_mul_inverseTwist_cube_over k r hm
  have four := sMatrix_pow_four_over k r hm
  have nz := ribbonGlobalDimension_ne_zero_over k r hm
  have gauss := (mul_comm _ _).trans (positive_mul_negativeGaussSum k r hm)
  exact ⟨x, y, hx, hy, (ModularData.scalar_relations_of_lift cube four nz ρ hx hy).2,
    ModularData.scalar_pow_twelve_of_lift cube four gauss nz ρ hx hy⟩

omit hρ in
/-- A power of the lifted translation is scalar at every multiple of the projective level. -/
theorem ribbon_linearLift_T_pow {y : k}
    (hy : (ρ T : Matrix I I k) = y • diagonal (fun i => (t i)⁻¹))
    {m : ℕ} (hmul : N ∣ m) :
    ((ρ T ^ m : GL I k) : Matrix I I k) = y ^ m • (1 : Matrix I I k) := by
  rw [Units.val_pow_eq_pow_val, hy, smul_pow, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 2
  funext i
  rw [Pi.pow_apply, inv_pow, (ribbonTwistLevelOver_dvd_iff k r m).mp hmul i, inv_one]

/-- The order splits into its projective part and the order of the vacuum eigenvalue. -/
theorem ribbon_linearLift_order_eq_lcm {y : k}
    (hy : (ρ T : Matrix I I k) = y • diagonal (fun i => (t i)⁻¹)) :
    n = Nat.lcm N (orderOf y) := by
  have hdvd := ribbon_linearLift_level_dvd k r hm ρ hρ
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [ribbon_linearLift_T_pow k r ρ hy (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), one_smul, Units.val_one]
  · refine Nat.lcm_dvd hdvd (orderOf_dvd_of_pow_eq_one ?_)
    have e := ribbon_linearLift_T_pow k r ρ hy hdvd
    rw [pow_orderOf_eq_one, Units.val_one] at e
    let u := fusionUnitClass (C := C) k
    simpa using congrFun (congrFun e.symm u) u

variable [CharZero k]

omit hρ in
include hm in
/-- The anomaly has order dividing twice the projective level. -/
theorem gaussSum_ratio_pow_two_mul_level : (τ₊ / τ₋) ^ (2 * N) = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k N
  obtain ⟨-, hp, hm'⟩ := ribbonData_mem_of_period k r dvd_rfl (ribbonDimension_mem_levelField k r hm)
  exact indicatorValueField_pow_two_mul hζ ((indicatorValueField k N).div_mem hp hm')
    (gaussSum_ratio_torsion k r hm)

/-- The linear level is a divisor of twelve times the projective one. -/
theorem ribbon_linearLift_order_dvd : n ∣ 12 * N := by
  obtain ⟨_, y, -, hy, -, hy12⟩ := ribbon_linearLift_scalars k r hm ρ hρ
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  rw [ribbon_linearLift_T_pow k r ρ hy (dvd_mul_left _ _), pow_mul y, hy12,
    ← pow_mul, gaussSum_ratio_pow_two_mul_level k r hm, one_smul, Units.val_one]

theorem ribbon_linearLift_order_pos : 0 < n :=
  Nat.pos_of_dvd_of_pos (ribbon_linearLift_order_dvd k r hm ρ hρ)
    (Nat.mul_pos (by decide) (ribbonTwistLevelOver_pos k r))

/-- The exact linear level, including the converse and level zero. -/
theorem ribbon_linearLift_gamma_le_ker_iff (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ ρ.ker ↔ n ∣ m := by
  apply gamma_le_ker_iff_of_projective_congruence ρ hρ
  · rw [projectiveTranslationOrder]
    exact (ribbonTwistLevelOver_pos k r).ne'
  · rw [projectiveTranslationOrder, ribbon_projective_gamma_le_ker_iff_over]

/-- The order of the image is bounded by the order of the finite modular group. -/
theorem ribbon_linearLift_range :
    Finite ρ.range ∧ Nat.card ρ.range ≤ Nat.card SL(2, ZMod n) := by
  have : NeZero n := ⟨(ribbon_linearLift_order_pos k r hm ρ hρ).ne'⟩
  exact CongruenceProjection.range_card_le_of_gamma_le_ker ρ
    ((ribbon_linearLift_gamma_le_ker_iff k r hm ρ hρ n).mpr dvd_rfl)

/-- Every entry is defined over the cyclotomic field at the linear level. -/
theorem ribbon_linearLift_mem_levelField (g : SL(2, ℤ)) (i j : I) :
    ρ g i j ∈ indicatorValueField k n := by
  let F := indicatorValueField k n
  obtain ⟨x, y, hx, hy, hxy, -⟩ := ribbon_linearLift_scalars k r hm ρ hρ
  have hNF : indicatorValueField k N ≤ F :=
    indicatorValueField_le_of_dvd (ribbon_linearLift_level_dvd k r hm ρ hρ)
  have hyF : y ∈ F := by
    apply IntermediateField.subset_adjoin ℚ
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ribbon_linearLift_order_eq_lcm k r hm ρ hρ hy]
    exact Nat.dvd_lcm_right _ _
  have hxF : x ∈ F := by
    have e : x = (y ^ 3 * τ₋)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).symm.trans hxy)
    rw [e, ← integerGaussSumOver_neg_one]
    exact F.inv_mem (F.mul_mem (F.toSubalgebra.pow_mem hyF 3)
      (hNF (integerGaussSumOver_mem_levelField k r hm (-1))))
  refine ModularData.linearLift_mem_subfield ρ F.toSubfield ?_ ?_ g i j
  · intro a b
    rw [hx, Matrix.smul_apply, smul_eq_mul]
    exact F.mul_mem hxF (hNF (sMatrix_mem_levelField k r hm a b))
  · intro a b
    rw [hy, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    apply F.mul_mem hyF
    split
    · exact F.inv_mem (hNF (twistScalar_mem_levelField k r a))
    · exact F.zero_mem

/-- The lift comes from a unique action of the finite modular group with
coefficients in the cyclotomic field of its exact level. -/
theorem ribbon_linearLift_model :
    ∃! π : SL(2, ZMod n) →* GL I (indicatorValueField k n),
      ∀ g i j, (π (CongruenceProjection.reduction n g) i j : k) = ρ g i j := by
  have : NeZero n := ⟨(ribbon_linearLift_order_pos k r hm ρ hρ).ne'⟩
  exact ModularData.existsUnique_congruence_model ρ
    ((ribbon_linearLift_gamma_le_ker_iff k r hm ρ hρ n).mpr dvd_rfl)
    (indicatorValueField k n).toSubfield (ribbon_linearLift_mem_levelField k r hm ρ hρ)

/-- Arbitrary choices of primitive root give the same field of definition. -/
theorem ribbon_linearLift_mem_adjoin {ζ : k} (root : IsPrimitiveRoot ζ n)
    (g : SL(2, ℤ)) (i j : I) :
    ρ g i j ∈ IntermediateField.adjoin ℚ {ζ} := by
  have : NeZero n := ⟨(ribbon_linearLift_order_pos k r hm ρ hρ).ne'⟩
  rw [← indicatorValueField_eq_adjoin_root root]
  exact ribbon_linearLift_mem_levelField k r hm ρ hρ g i j

omit hρ in
/-- The projective ribbon action admits exactly twelve linear lifts. -/
theorem card_ribbon_linearLifts :
    Nat.card {σ : SL(2, ℤ) →* GL I k // ProjGenLinGroup.mk.comp σ = R} = 12 := by
  have : Nonempty I := ⟨fusionUnitClass (C := C) k⟩
  exact natCard_mk_comp_eq R

end CatLib.FusionCenter
