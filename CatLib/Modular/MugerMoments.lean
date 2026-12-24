/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:05:05 +08:00
-/
module

public import CatLib.Modular.SecondGaussNorm
public import CatLib.Modular.Transitive.Row
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.MugerIntersection

/-! # Weighted twist moments of a nondegenerate subcategory and its centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory Limits MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (S : ClosedSimpleClasses ℂ C) (nd : IsMugerNondegenerate S.Category) (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "A" => {i : L // S.mem i}
local notation "B" => {i : L // S.centralizer.mem i}
include nd

theorem subcategory_codegree (i : A) :
    IsIntegral ℤ ((∑ j : A, d j.val ^ 2) / d i.val ^ 2) := by
  let := Fintype.ofEquiv _ S.simpleEquiv.symm
  have hm := ((S.restrictRibbon r).isModular_iff_isMugerNondegenerate).mpr nd
  have h := ribbonCodegree_isIntegral (S.restrictRibbon r) hm (S.simpleEquiv.symm i)
  simp_rw [Transitive.factor_dim r S,Equiv.apply_symm_apply] at h
  rw [← Equiv.sum_comp S.simpleEquiv]
  exact h

theorem secondGauss_subcategory :
    let g := ∑ i : A, d i.val ^ 2 * t i.val ^ 2
    ∃ w : ℂ, IsIntegral ℤ w ∧ g * conj g = (∑ i : A, d i.val ^ 2) * w := by
  let := Fintype.ofEquiv _ S.simpleEquiv.symm
  have hm := ((S.restrictRibbon r).isModular_iff_isMugerNondegenerate).mpr nd
  have h := secondGaussSum_divisibility (S.restrictRibbon r) hm
  simp only [higherGaussSum,Transitive.factor_dim r S,← Transitive.factor_twist r S] at h
  simp only [← Equiv.sum_comp S.simpleEquiv]
  exact h

omit nd [Fintype (SimpleClass C)] in
theorem central_pair_twist (i j k : L) (c : Centralizes i.rep j.rep)
    (e : k.rep ≅ i.rep ⊗ j.rep) : t k = t i * t j := by
  have q : e.hom ≫ r.θ.hom.app (i.rep ⊗ j.rep) = r.θ.hom.app k.rep ≫ e.hom :=
    r.θ.hom.naturality e.hom
  change (doubleBraiding i.rep j.rep).hom = 𝟙 _ at c
  rw [r.tensor,c,Category.id_comp,← twistScalar_smul_id ℂ r i,
    ← twistScalar_smul_id ℂ r j,← twistScalar_smul_id ℂ r k] at q
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, smul_smul] at q
  change (t j * t i) • e.hom = t k • (𝟙 k.rep ≫ e.hom) at q
  rw [Category.id_comp,mul_comm (t j)] at q
  have ne : e.hom ≠ 0 := fun z => id_nonzero k.rep (by
    have h := e.hom_inv_id
    rw [z,zero_comp] at h
    exact h.symm)
  exact smul_left_injective ℂ ne q.symm

theorem muger_weighted_sum (f : L → ℂ) (n : ℕ)
    (prod : ∀ i j k : L, S.mem i → S.centralizer.mem j →
      (k.rep ≅ i.rep ⊗ j.rep) → f k = d i ^ 2 * f j) :
    (∑ k : L, f k * t k ^ n) = (∑ i : A, d i.val ^ 2 * t i.val ^ n) *
      ∑ j : B, f j.val * t j.val ^ n := by
  let := Fintype.ofEquiv _ S.simpleEquiv.symm
  let := Fintype.ofEquiv _ S.centralizer.simpleEquiv.symm
  rw [← Equiv.sum_comp (S.multiplicationEquiv nd),Fintype.sum_prod_type,
    ← Equiv.sum_comp S.simpleEquiv,← Equiv.sum_comp S.centralizer.simpleEquiv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let i := S.simpleEquiv a
  let j := S.centralizer.simpleEquiv b
  let k := S.multiplicationEquiv nd (a,b)
  let e : k.rep ≅ i.val.rep ⊗ j.val.rep := S.multiplicationRepIso nd a b ≪≫
    ((S.underlyingRepIso a).symm ⊗ᵢ (S.centralizer.underlyingRepIso b).symm)
  have c : Centralizes i.val.rep j.val.rep :=
    (show Centralizes j.val.rep i.val.rep from j.property i.val.rep
      ((S.simple_rep _).mpr i.property)).symm
  change f k * t k ^ n = d i.val ^ 2 * t i.val ^ n * (f j.val * t j.val ^ n)
  rw [prod _ _ _ i.property j.property e,central_pair_twist r _ _ _ c e,mul_pow]
  ring

theorem muger_square_sum (f : L → ℂ)
    (prod : ∀ i j k : L, S.mem i → S.centralizer.mem j →
      (k.rep ≅ i.rep ⊗ j.rep) → f k = d i ^ 2 * f j) :
    (∑ k : L, f k) = (∑ i : A, d i.val ^ 2) * ∑ j : B, f j.val := by
  simpa only [pow_zero,mul_one] using S.muger_weighted_sum nd r f 0 prod

end CatLib.ClosedSimpleClasses
