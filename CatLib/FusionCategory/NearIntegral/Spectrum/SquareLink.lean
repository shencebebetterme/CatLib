/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:58:06 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedLink

/-! # The square of the Galois vacuum from the ordinary links -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "Q" => fun j i : L => if B i = 0 then D i * S j i else 0
include h

omit [Fintype (SimpleClass (Center C))] in
theorem paired_link (i l j : L) (s : E i = D l ∨ E i = -D l)
    (e : (D z)^2 * W.σ (D i * S j i) = D l * S j l)
    (test : 0 < A i → B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i) :
    E i * E i * S j i / D i - D i * S j i =
      ((D z)^2 - 1) * (Q j i - W.σ.symm (Q j l)) := by
  have nz := W.nz i
  have nl := W.nz z
  have miss (a : A l = 0) : B l ≠ 0 := by
    intro b
    apply W.nz l
    rw [show D l = _ from decomp h p l,a,b]
    simp
  change E i * E i * S j i / D i - D i * S j i =
    ((D z)^2 - 1) * ((if B i = 0 then D i * S j i else 0) -
      W.σ.symm (if B l = 0 then D l * S j l else 0))
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · obtain ⟨w,b⟩ := W.pure h i l s a.symm
    have bi : B i ≠ 0 := by
      intro bi
      apply nz
      rw [show D i = _ from decomp h p i,← a,bi]
      simp
    rw [w,ite_eq_right bi,ite_eq_right (miss b),map_zero]
    field_simp
    ring
  have t := (W.pair_of_pos h i l s a).2
  have ma := mul_pos W.mp a
  by_cases b : B i = 0
  · rw [ite_eq_left b,ite_eq_right (show B l ≠ 0 by omega),map_zero,W.ordinary_eval h i b]
    field_simp
    ring
  rw [ite_eq_right b]
  by_cases c : B l = 0
  · have inv : W.σ.symm (D z) = (D z)⁻¹ := by
      apply W.σ.injective
      rw [AlgEquiv.apply_symm_apply,map_inv₀,W.inverse,inv_inv]
    rw [ite_eq_left c,← e,map_mul,map_pow,inv,AlgEquiv.symm_apply_apply,W.reverse_eval h i l s c]
    field_simp
    ring
  have same : E i = D i := by
    rw [W.decomp_move h i,show D i = _ from decomp h p i,show m*A i - B i = B i by
      rcases test a with w|w|w <;> omega]
  rw [ite_eq_right c,map_zero,same]
  field_simp
  ring

omit h W in
private theorem dual_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    (R : RibbonStructure T) (j : SimpleClass T) :
    ribbonSimpleDimension R (fusionDualClass ℂ j) = ribbonSimpleDimension R j :=
  ribbonSimpleDimension_dual_over ℂ R j

omit h W in
private theorem square_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (v j : SimpleClass T) :
    (∑ a, ribbonSimpleDimension R a ^ 2) *
      ((fusionMultiplicity ℂ v.rep v.rep j.rep : ℂ) - if fusionUnitClass ℂ = j then 1 else 0) =
      ∑ i, (R.sMatrix ℂ v i * R.sMatrix ℂ v i * R.sMatrix ℂ (fusionDualClass ℂ j) i /
          ribbonSimpleDimension R i - ribbonSimpleDimension R i * R.sMatrix ℂ (fusionDualClass ℂ j) i) := by
  have o := sMatrix_orthogonality R hm (fusionUnitClass ℂ) j
  simp only [sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension] at o
  rw [mul_sub,categorical_verlinde R hm,sum_sub_distrib,o]
  split_ifs <;> simp only [mul_one, mul_zero]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)

include mem in
theorem square_link
    (test : ∀ i, 0 < A i → B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i) (j : L) :
    G^2 * ((fusionMultiplicity ℂ z.rep z.rep j.rep : ℂ) - if (u) = j then 1 else 0) =
      if (T).centralizer.mem j then
        ((D z)^2-1)*(P : ℂ)*(D j - W.σ (D j)) else 0 := by
  obtain ⟨π,s⟩ := W.signed_link
  let a := fusionDualClass ℂ j
  have e := square_aux (r) (centerRibbon_isModular p W.hs) z j
  rw [← W.square] at e
  simp only [W.row,W.dim_eq] at e
  have eq (i : L) := W.paired_link h i (π i) a (s i).1 ((s i).2 a) (test i)
  rw [e]
  dsimp only [a] at eq
  simp_rw [eq]
  rw [← mul_sum,sum_sub_distrib,← map_sum,Equiv.sum_comp π (Q a),W.ordinary_link mem]
  have dual : (T).centralizer.mem a ↔ (T).centralizer.mem j :=
    ⟨fun t => (fusionDualClass_involutive ℂ j) ▸ (T).centralizer.dual _ t, (T).centralizer.dual j⟩
  have same : D a = D j := by
    rw [← W.dim_eq,← W.dim_eq]
    exact dual_aux (r) j
  have inv : W.σ.symm (D j) = W.σ (D j) := by
    apply W.σ.injective
    rw [AlgEquiv.apply_symm_apply,W.twice h]
  rw [if_congr dual rfl rfl,same]
  split_ifs
  · rw [map_mul,map_sum,inv]
    simp only [map_intCast]
    ring
  simp

end Column
end Spectrum
end CatLib.IsNearIntegralAt
