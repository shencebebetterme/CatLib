/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:05:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRestriction.Truncate

/-! # Compression of matrix units to a central subring -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.TransferRestriction
open CategoryTheory MonoidalCategory Limits Finset
open FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option quotPrecheck false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "T" => transferBasis p
local notation "Q" => univ.filter S.mem
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
local notation "tr" => underlyingPivotalTrace ℂ p U


theorem scalar_action {B : Center C} [Simple B] (s : B ⟶ U) (r : U ⟶ B) (sr : s ≫ r = 𝟙 B)
    (Y : U ⟶ U) (hc : ∀ a, Y ≫ a = a ≫ Y) :
    ∃ c : ℂ, ∀ v : B ⟶ U, v ≫ Y = c • v := by
  obtain ⟨c,w⟩ := endomorphism_simple_eq_smul_id ℂ (s ≫ Y ≫ r)
  refine ⟨c,fun v => ?_⟩
  calc
    _ = s ≫ ((r ≫ v) ≫ Y) := by simp only [← Category.assoc,sr,Category.id_comp]
    _ = (s ≫ Y ≫ r) ≫ v := by rw [← hc]; simp only [Category.assoc]
    _ = _ := by rw [← w,Linear.smul_comp,Category.id_comp]

theorem coeff (i : I) (a : U ⟶ U) :
    tr (T (fusionDualClass ℂ i) ≫ a) = (T).repr a i * pivotalDimension ℂ p U.1 := by
  have pair (k : I) : tr (T (fusionDualClass ℂ i) ≫ T k) =
      if k=i then pivotalDimension ℂ p U.1 else 0 := by
    simpa only [transferBasis_apply,fusionDualClass_involutive ℂ i] using
      transferPairing p k (fusionDualClass ℂ i)
  conv_lhs => rw [← (T).sum_repr a]
  simp only [Preadditive.comp_sum,Linear.comp_smul,map_sum,map_smul,smul_eq_mul,pair,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

variable {S} (hc : Central S)
include hc

theorem compress {B : Center C} [Simple B] (s : B ⟶ U) (r : U ⟶ B) (sr : s ≫ r = 𝟙 B)
    (f : B ⟶ U) (g : U ⟶ B) (a : ℂ) (fg : f ≫ g = a • 𝟙 B) :
    restrict S p (g ≫ f) = a • restrict S p (r ≫ s) := by
  change ∑ i ∈ Q, (T).repr (g ≫ f) i • T i = a • ∑ i ∈ Q, (T).repr (r ≫ s) i • T i
  rw [smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [smul_smul]
  congr 1
  have n : pivotalDimension ℂ p U.1 ≠ 0 :=
    fun z => (inductionEnd_unit_dimension_pos (C:=C) p).ne' (congrArg Complex.re z)
  apply mul_right_cancel₀ n
  rw [mul_assoc,← coeff,← coeff]
  let Y := T (fusionDualClass ℂ i)
  obtain ⟨c,w⟩ := scalar_action s r sr Y (commute_basis p hc _ (S.dual _ (mem_filter.mp hi).2))
  have cyc (j : B ⟶ U) (k : U ⟶ B) :
      tr (Y ≫ k ≫ j) = pivotalScalarTrace ℂ p B.1 ((j ≫ Y ≫ k).f) := by
    rw [← Category.assoc]
    exact pivotalScalarTrace_cyclic ℂ p (Y ≫ k).f j.f
  rw [cyc f g,cyc s r,← Category.assoc,← Category.assoc s,w,w,
    Linear.smul_comp,Linear.smul_comp,fg,sr]
  change pivotalScalarTrace ℂ p B.1 (c • a • 𝟙 B.1) =
    a * pivotalScalarTrace ℂ p B.1 (c • 𝟙 B.1)
  simp only [map_smul,smul_eq_mul]
  ring

theorem block_scalar {B : Center C} [Simple B] (s : B ⟶ U) (r : U ⟶ B) (sr : s ≫ r = 𝟙 B) :
    let Y := restrict S p (r ≫ s)
    ∃ c : ℂ, (∀ v : B ⟶ U, v ≫ Y = c • v) ∧ Y ≫ Y = c • Y := by
  intro Y
  obtain ⟨c,h⟩ := scalar_action s r sr Y (commute p hc _)
  refine ⟨c,h,?_⟩
  have e : (r ≫ s) ≫ Y = c • (r ≫ s) := by rw [Category.assoc,h,Linear.comp_smul]
  exact (mul S p (r ≫ s) (r ≫ s)).symm.trans
    ((congrArg (restrict S p) e).trans (map_smul _ _ _))

end CatLib.InducedUnit.TransferRestriction
