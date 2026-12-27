/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:45:26 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.Modular.CentralCharge
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.HigherGaussGalois
public import CatLib.Modular.ColumnCharge

/-! # The square of the Galois vacuum at odd twist level -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Finset
open scoped ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

private theorem sum_three {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (s : ι → ι → ℂ) (w : ι → ℂ) :
    (∑ i, ∑ j, (∑ k, s i k * s j k * w k) * (u i * v j)) =
    ∑ k, (∑ i, u i * s i k) * (∑ j, v j * s j k) * w k := by
  simp_rw [sum_mul]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "D" => (∑ i : L, (d i)^2)
local notation "g" => ribbonGaussSum r
local notation "N" => fun i j a : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep a) : ℂ)

include hm
private theorem twisted_product (z : L) (sd : fusionDualClass ℂ z = z) (k : L) :
    (∑ i : L, (S z i * t i) * S i k) * (∑ j : L, (S z j * (t j)⁻¹) * S j k) =
      D * (S z k * S z k) := by
  have e := congrArg conj (sMatrix_inverseTwist_sMatrix r z (fusionDualClass ℂ k))
  have real (i : L) : conj (S z i) = S z i := by rw [← sMatrix_dual_left,sd]
  simp only [map_sum,map_mul,map_inv₀,real,sMatrix_dual_right,ribbonTwist_dual,
    Complex.conj_conj] at e
  simp_rw [← Complex.inv_eq_conj (ribbonTwist_norm_one r _),inv_inv] at e
  rw [e,sMatrix_inverseTwist_sMatrix,← gaussSum_mul_conj r hm]
  have nz (i : L) : t i ≠ 0 := by
    intro h; have := ribbonTwist_norm_one r i; simp [h] at this
  field_simp [nz]

/-- The two rows obtained by multiplying a self-dual S-row by the twist and
its inverse have convolution equal to the global dimension times the square
of the row label in the fusion ring. -/
theorem twist_row_convolution (z : L) (sd : fusionDualClass ℂ z = z) (a : L) :
    (∑ i : L, ∑ j : L, N i j a * (t i / t j) * (S z i * S z j)) = D * N z z a := by
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero _ r.isSpherical
  let w := fun k : L => S (fusionDualClass ℂ a) k / d k
  apply mul_left_cancel₀ nz
  calc
    _ = ∑ i : L, ∑ j : L, (∑ k : L, S i k * S j k * w k) *
        (S z i * t i * (S z j * (t j)⁻¹)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [w]
      simp_rw [← mul_div_assoc,← categorical_verlinde r hm]
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [sum_three (fun i => S z i * t i) (fun j => S z j * (t j)⁻¹) (S) w]
      simp_rw [twisted_product r hm z sd]
      rw [categorical_verlinde r hm,mul_sum]
      exact sum_congr rfl fun k _ => by dsimp only [w]; ring


/-- If the automorphism squaring twists takes the normalized character of
z to dimension, the second indicators are the multiplicities in z ⊗ z. -/
theorem secondIndicator_galois_square (z : L) (sd : fusionDualClass ℂ z = z)
    (τ : ℂ ≃ₐ[ℚ] ℂ) (pow : ∀ i, τ (t i) = t i ^ 2)
    (row : ∀ i, τ (S z i) = τ (d z) * d i) (a : L) :
    secondIndicator r.toBraidingTwist.toPivotal a.rep = N z z a := by
  have ort := sMatrix_orthogonality r hm z z
  rw [sd,ite_eq_left rfl] at ort
  have eq : τ D = τ (d z)^2 * D := by
    conv_lhs => rw [← ort,map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,row]; ring
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero _ r.isSpherical
  apply mul_left_cancel₀ nz
  apply mul_left_cancel₀ (pow_ne_zero 2 ((_root_.map_ne_zero τ).mpr (ribbonSimpleDimension_ne_zero r z)))
  have e := congrArg τ (twist_row_convolution r hm z sd a)
  rw [map_mul,eq,map_natCast] at e
  rw [← mul_assoc _ D (N z z a),← e]
  have f := modular_secondIndicator r hm a
  unfold ribbonIndicatorNumerator ModularData.bantaySum at f
  change D * _ = _ at f
  rw [f,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_div₀,map_natCast,pow,row,div_pow]
  ring

theorem galois_square_multiplicity (z : L) (sd : fusionDualClass ℂ z = z)
    (τ : ℂ ≃ₐ[ℚ] ℂ) (pow : ∀ i, τ (t i) = t i ^ 2)
    (row : ∀ i, τ (S z i) = τ (d z) * d i) (a : L) :
    fusionMultiplicity ℂ z.rep z.rep a.rep =
      if Nonempty (a.rep ≅ (a.repᘁ : C)) then 1 else 0 := by
  have e := secondIndicator_galois_square r hm z sd τ pow row a
  dsimp only at e
  split
  · next h =>
      rcases secondIndicator_selfDual r.toBraidingTwist.toPivotal _ h.some with s|s
      · exact_mod_cast e.symm.trans s
      have q := congrArg Complex.re (e.symm.trans s)
      simp only [Complex.natCast_re,Complex.neg_re,Complex.one_re] at q
      linarith [Nat.cast_nonneg (α:=ℝ) (fusionMultiplicity ℂ z.rep z.rep a.rep)]
  · next h =>
      rw [secondIndicator_of_not_selfDual _ _ h] at e
      exact_mod_cast e.symm

/-- In a modular category of odd twist level a simple square is exactly
the sum of all self-dual simples. All their second indicators are +1. -/
theorem odd_level_square (odd : Odd (ribbonTwistLevel r)) :
    ∃ z : L, fusionDualClass ℂ z = z ∧ ∀ a : L,
      secondIndicator r.toBraidingTwist.toPivotal a.rep = N z z a ∧
      fusionMultiplicity ℂ z.rep z.rep a.rep =
        if Nonempty (a.rep ≅ (a.repᘁ : C)) then 1 else 0 := by
  obtain ⟨τ,tau⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r)
    (Nat.coprime_two_right.mpr odd)
  have pow (i : L) : τ (t i) = t i ^ 2 :=
    tau _ ((ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _) i)
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r hm τ.toRingEquiv
  let z := π.symm (fusionUnitClass ℂ)
  have row (i : L) : τ (S z i) = τ (d z) * d i := by
    have q : τ (S z i / d z) = S (π z) i / d (π z) := move z i
    rw [map_div₀,show π z = _ from π.apply_symm_apply (fusionUnitClass ℂ),
      ribbonDimension_vacuum,div_one,sMatrix_vacuum_over] at q
    exact ((div_eq_iff ((_root_.map_ne_zero τ).mpr
      (ribbonSimpleDimension_ne_zero r z))).mp q).trans (mul_comm _ _)
  have sd : fusionDualClass ℂ z = z := by
    by_contra ne
    have v := sMatrix_orthogonality r hm z (fusionDualClass ℂ z)
    rw [fusionDualClass_involutive ℂ z,ite_eq_right (Ne.symm ne)] at v
    have q := sMatrix_orthogonality r hm z z
    have dual (i : L) : S (fusionDualClass ℂ z) i = S z i := by
      rw [sMatrix_dual_left,← sMatrix_dual_right]
      exact τ.injective (by rw [row,row,ribbonSimpleDimension_dual])
    simp_rw [dual] at q
    simp only [v,ite_true] at q
    exact sphericalGlobalDimension_ne_zero _ r.isSpherical q.symm
  exact ⟨z,sd,fun a => ⟨secondIndicator_galois_square r hm z sd τ pow row a,
    galois_square_multiplicity r hm z sd τ pow row a⟩⟩

end CatLib.FusionCenter
