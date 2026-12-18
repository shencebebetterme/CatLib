/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:42:20 +08:00
-/
module

public import CatLib.Modular.Transitive.Action

/-! # Fields of values and the regular Galois orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "f" => fusionFPDim ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

namespace Action
variable (h : Action r)
include h

theorem row (i : L) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    (∀ j, S i j = σ (d j) * d i) ∧ σ D = D / d i^2 := by
  obtain ⟨σ,act⟩ := h.move i
  refine ⟨σ,fun j => by rw [act,div_mul_cancel₀ _ (ribbonSimpleDimension_ne_zero r i)],?_⟩
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r h.modular σ.toRingEquiv
  have e : π u = i := by
    apply column_fixed_label r h.modular
    intro j
    rw [← move,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over]
    exact act j
  have w := galois_normalized_weight r h.modular σ.toRingEquiv π move (fusionUnitClass ℂ)
  rw [e,ribbonDimension_vacuum,one_pow,one_div,map_inv₀] at w
  exact inv_injective (w.trans (inv_div D _).symm)

theorem degree : Module.finrank ℚ (columnField r u) = Fintype.card L := by
  have eq : CharacterOrbit.fieldOfValues (simpleBasis ℂ) (hopfLinkCharacter r u) =
      columnField r u := by simp only [CharacterOrbit.fieldOfValues,columnField,hopf]
  rw [← eq]
  exact (CharacterOrbit.full _ _ (by simpa only [vacuum] using h.independent_dimension)).1

omit h [Fintype (SimpleClass C)] in
theorem simple_mem (i : L) : d i ∈ columnField r u := by
  have a : S u i / d u ∈ columnField r u := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  rw [ribbonDimension_vacuum,div_one,sMatrix_vacuum_over] at a
  exact a

omit h in
theorem global_mem : D ∈ columnField r u :=
  (columnField r u).sum_mem fun i _ => pow_mem (simple_mem i) 2

theorem field : ℚ⟮D⟯ = columnField r u := by
  let K := ℚ⟮D⟯
  let := columnField_finite r u
  have le : K ≤ columnField r u := IntermediateField.adjoin_simple_le_iff.mpr global_mem
  let := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion le).injective
  apply IntermediateField.eq_of_le_of_finrank_le le
  rw [h.degree,← AlgHom.card ℚ K ℂ]
  choose σ _ e using h.row
  let ρ (i : L) := (σ i).toAlgHom.comp K.val
  apply Fintype.card_le_of_injective ρ
  intro i j eq
  have a : σ i D = σ j D := DFunLike.congr_fun eq (IntermediateField.AdjoinSimple.gen ℚ D)
  rw [e,e,div_eq_mul_inv,div_eq_mul_inv] at a
  exact h.squares (inv_injective (mul_left_cancel₀
    (ribbonGlobalDimension_ne_zero_over ℂ r h.modular) a))

theorem matrix_mem (i j : L) : S i j ∈ ℚ⟮D⟯ := by
  obtain ⟨σ,eq,_⟩ := h.row i
  let K := columnField r u
  let := columnField_abelian r u
  let x : K := ⟨d j,simple_mem j⟩
  have a : ((σ.restrictNormal K x):ℂ) = σ (d j) := σ.restrictNormal_commutes K x
  rw [h.field,eq,← a]
  exact K.mul_mem (Subtype.property _) (simple_mem i)

theorem matrix_field : IntermediateField.adjoin ℚ (Set.range fun a : L × L => S a.1 a.2) =
    ℚ⟮D⟯ := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact h.matrix_mem i j
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    apply IntermediateField.sum_mem
    intro i _
    apply pow_mem
    exact IntermediateField.subset_adjoin ℚ _ ⟨(u,i),sMatrix_vacuum_over ℂ r i⟩

theorem regular (i : L) :
    ∃! σ : (columnField r u) ≃ₐ[ℚ] (columnField r u),
      ∀ j : L, (σ ⟨d j,simple_mem j⟩ : ℂ) = S i j / d i := by
  let K := columnField r u
  let := columnField_abelian r u
  obtain ⟨τ,act⟩ := h.move i
  refine ⟨τ.restrictNormal K,fun j => ((τ.restrictNormal_commutes K
    (⟨d j,simple_mem j⟩ : K))).trans (act j),fun σ hσ => ?_⟩
  suffices E : σ.toAlgHom = (τ.restrictNormal K).toAlgHom from
    AlgEquiv.ext fun x => DFunLike.congr_fun E x
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨j,rfl⟩
  apply Subtype.ext
  have e : S u j / d u = d j := (hopf r u j).symm.trans (vacuum r j)
  let x : K := ⟨S u j / d u,IntermediateField.subset_adjoin ℚ _ ⟨j,rfl⟩⟩
  change (σ x:ℂ) = (τ.restrictNormal K x:ℂ)
  have he : x = (⟨d j,simple_mem j⟩ : K) := Subtype.ext e
  rw [he,hσ]
  exact (act j).symm.trans (τ.restrictNormal_commutes K (⟨d j,simple_mem j⟩ : K)).symm

theorem inverse_dimension (i : L) : IsIntegral ℤ (d i)⁻¹ := by
  obtain ⟨σ,_,act⟩ := h.row i
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r h.modular σ.symm.toRingEquiv
  have a := galois_normalized_weight r h.modular σ.symm.toRingEquiv π move (fusionUnitClass ℂ)
  rw [ribbonDimension_vacuum,one_pow] at a
  have b := congrArg σ a
  change σ (σ.symm (1/D)) = _ at b
  rw [σ.apply_symm_apply,map_div₀,act] at b
  have nz := ribbonGlobalDimension_ne_zero_over ℂ r h.modular
  have e : (d i)⁻¹ ^ 2 = σ (d (π u) ^ 2) := by
    rw [inv_pow,← (eq_div_iff (div_ne_zero nz (pow_ne_zero 2
      (ribbonSimpleDimension_ne_zero r i)))).mp b,one_div]
    field_simp
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [e]
  have int : IsIntegral ℤ (d (π u)) := pivotalDimension_isIntegral ℂ _ _
  exact (int.pow 2).map σ.toRingHom.toIntAlgHom

theorem matrix_unit (i j : L) : IsIntegral ℤ (S i j) ∧ IsIntegral ℤ (S i j)⁻¹ ∧
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, conj (σ (S i j)) = σ (S i j) := by
  obtain ⟨τ,eq,_⟩ := h.row i
  have int (a : L) : IsIntegral ℤ (d a) := pivotalDimension_isIntegral ℂ _ _
  have real (σ : ℂ ≃ₐ[ℚ] ℂ) (a : L) : conj (σ (d a)) = σ (d a) :=
    sphericalDimension_galois_real _ r.isSpherical σ _
  rw [eq,mul_inv]
  refine ⟨((int j).map τ.toRingHom.toIntAlgHom).mul (int i),?_,fun σ => ?_⟩
  · rw [← map_inv₀]
    exact ((h.inverse_dimension j).map τ.toRingHom.toIntAlgHom).mul (h.inverse_dimension i)
  · rw [map_mul,map_mul,real,show conj (σ (τ (d j))) = σ (τ (d j)) from real (τ.trans σ) j]

end Action

end CatLib.Transitive
