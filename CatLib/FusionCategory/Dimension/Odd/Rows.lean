/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:49:14 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Induction
public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.FusionCategory.Center.TransferLines

/-! # Orthogonality on restricting normalized Hopf rows -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

open FusionCenter.Restriction ModularDimension
open scoped ComplexConjugate
attribute [local instance] BraidedFusionCategory.ofExisting
namespace Data
variable (D : Data C) [Fintype (SimpleClass (Center C))]
local notation "R" => ribbonCenterOfSpherical ℂ D.p D.hs
local notation "S" => centerNormalizedS D.p (R)
local notation "H" => centerBraidingTwist_induced D.p

def row (b : L) (i : I) : ℂ := ∑ j : L, S j b * coeff j i

omit [Fintype (SimpleClass (Center C))] in
theorem swap (b c : L) : S b c = S c b :=
  congrArg (· / _) (sMatrix_swap (R) b c)

theorem row_unit (b : L) : D.row b (u) = vacuum b := by
  unfold row
  simp_rw [D.swap _ b]
  exact s_fixed D.p D.hs (R) (H) b

theorem row_dual (b : L) (i : I) : D.row (fusionDualClass ℂ b) i = conj (D.row b i) := by
  rw [row,row,map_sum]
  apply sum_congr rfl
  intro j _
  change (R).sMatrix ℂ j _ / _ * _ = conj ((R).sMatrix ℂ j _ / _ * _)
  rw [map_mul,map_div₀,map_natCast,sMatrix_dual_right,D.global,map_natCast]

theorem dual_row (b : L) (i : I) : D.row b (fusionDualClass ℂ i) = conj (D.row b i) := by
  unfold row
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (fusionDualClass_involutive (C:=Center C) ℂ).bijective).symm
    _ _ ?_
  suffices ∀ j : L, S (fusionDualClass ℂ j) b * coeff (fusionDualClass ℂ j) (fusionDualClass ℂ i) =
      conj (S j b * coeff j i) by
    intro j
    let e := Equiv.ofBijective _ (fusionDualClass_involutive (C:=Center C) ℂ).bijective
    simpa only [show fusionDualClass ℂ (e.symm j) = j from e.apply_symm_apply j] using this (e.symm j)
  intro j
  have e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ (i.repᘁ : C) (simple_rightDual ℂ i.rep)
  have m : coeff (fusionDualClass ℂ j) (fusionDualClass ℂ i) = coeff j i := by
    unfold coeff
    rw [hom_finrank_symmetric ℂ,hom_finrank_symmetric ℂ i.rep,
      (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq,dual_restriction_multiplicity]
  rw [m,map_mul,map_natCast]
  congr 1
  change (R).sMatrix ℂ _ _ / _ = conj ((R).sMatrix ℂ _ _ / _)
  rw [map_div₀,sMatrix_dual_left,D.global,map_natCast]

theorem row_restrict (b c : L) :
    ∑ i : I, D.row b i * coeff c i = S c b / S (v) b * vacuum b := by
  have orth (l : L) : ∑ j : L, S j b * conj (S j l) = if l = b then 1 else 0 := by
    have q := congrArg (fun A : Matrix L L ℂ => A l b)
      (centerNormalizedS_unitary D.p D.hs (R) (H))
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply,
      mul_comm] using q
  calc
    _ = ∑ j : L, S j b * (∑ i : I, (coeff j i : ℂ) * coeff c i) := by
      simp only [row,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = ∑ l : L, (∑ j : L, S j b * conj (S j l)) * (S c l / S (v) l * vacuum l) := by
      simp_rw [spectrum D.p D.hs (R) (H),mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_eq_single_of_mem b (mem_univ b)]
      · rw [orth, ite_eq_left rfl, one_mul]
      · intro l _ hl
        rw [orth, ite_eq_right hl, zero_mul]

theorem row_product (b c : L) :
    ∑ i : I, D.row b i * D.row c i =
      if fusionDualClass ℂ b = c then (vacuum b : ℂ) / S (v) b else 0 := by
  calc
    _ = ∑ j : L, (∑ i : I, D.row b i * coeff j i) * S j c := by
      have w (i : I) : D.row c i = ∑ j : L, S j c * coeff j i := rfl
      simp only [w,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = (S ^ 2) b c * ((vacuum b : ℂ) / S (v) b) := by
      rw [pow_two,Matrix.mul_apply,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [D.row_restrict,D.swap b j]
      ring
    _ = _ := by rw [centerNormalizedS_sq_apply D.p D.hs (R) (H),Matrix.one_apply,ite_mul,one_mul,zero_mul]

end Data
end CatLib.OddDimension
