/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:19:19 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperField

/-! # Algebraic units and integral squared dimensions in the super-modular case -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
variable (B : OddLine C) (h : Moves r)
set_option backward.isDefEq.respectTransparency false

namespace Moves
include h B

theorem matrix_mem (i j : L) : S i j ∈ ℚ⟮D⟯ := by
  obtain ⟨σ,eq,_⟩ := h.row B i
  let K := columnField r u
  let := columnField_abelian r u
  let x : K := ⟨d j,Action.simple_mem j⟩
  have a : ((σ.restrictNormal K x):ℂ) = σ (d j) := σ.restrictNormal_commutes K x
  rw [h.field B,eq,← a]
  exact K.mul_mem (Subtype.property _) (Action.simple_mem i)

theorem matrix_field : IntermediateField.adjoin ℚ (Set.range fun a : L × L => S a.1 a.2) =
    ℚ⟮D⟯ := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact h.matrix_mem B i j
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    apply IntermediateField.sum_mem
    intro i _
    apply pow_mem
    exact IntermediateField.subset_adjoin ℚ _ ⟨(u,i),sMatrix_vacuum_over ℂ r i⟩

omit B in
theorem regular (i : L) :
    ∃! σ : (columnField r u) ≃ₐ[ℚ] (columnField r u),
      ∀ j : L, (σ ⟨d j,Action.simple_mem j⟩ : ℂ) = S i j / d i := by
  let K := columnField r u
  let := columnField_abelian r u
  obtain ⟨τ,act⟩ := h i
  refine ⟨τ.restrictNormal K,fun j => ((τ.restrictNormal_commutes K
    (⟨d j,Action.simple_mem j⟩ : K))).trans (act j),fun σ hσ => ?_⟩
  suffices E : σ.toAlgHom = (τ.restrictNormal K).toAlgHom from
    AlgEquiv.ext fun x => DFunLike.congr_fun E x
  apply IntermediateField.adjoin_algHom_ext ℚ
  rintro _ ⟨j,rfl⟩
  apply Subtype.ext
  have e : S u j / d u = d j := (hopf r u j).symm.trans (vacuum r j)
  let x : K := ⟨S u j / d u,IntermediateField.subset_adjoin ℚ _ ⟨j,rfl⟩⟩
  change (σ x:ℂ) = (τ.restrictNormal K x:ℂ)
  have he : x = (⟨d j,Action.simple_mem j⟩ : K) := Subtype.ext e
  rw [he,hσ]
  exact (act j).symm.trans (τ.restrictNormal_commutes K (⟨d j,Action.simple_mem j⟩ : K)).symm


theorem inverse_dimension (i : L) : IsIntegral ℤ (d i)⁻¹ := by
  obtain ⟨σ,_,act⟩ := h.row B i
  obtain ⟨j,a⟩ := h.exhaustive B σ.symm
  have b := congrArg σ a
  rw [σ.apply_symm_apply,map_div₀,act] at b
  have nz := total_ne_zero r
  have e : (d i)⁻¹ ^ 2 = σ (d j ^ 2) := by
    rw [inv_pow]
    have w := (eq_div_iff (show σ (d j ^ 2) ≠ 0 by
      rw [map_ne_zero_iff _ σ.injective];exact pow_ne_zero _ (ribbonSimpleDimension_ne_zero r j))).mp b
    rw [div_eq_mul_inv] at w
    exact (mul_left_cancel₀ nz w).symm
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [e]
  have int : IsIntegral ℤ (d j) := pivotalDimension_isIntegral ℂ _ _
  exact (int.pow 2).map σ.toRingHom.toIntAlgHom

theorem matrix_unit (i j : L) : IsIntegral ℤ (S i j) ∧ IsIntegral ℤ (S i j)⁻¹ ∧
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, conj (σ (S i j)) = σ (S i j) := by
  obtain ⟨τ,eq,_⟩ := h.row B i
  have int (a : L) : IsIntegral ℤ (d a) := pivotalDimension_isIntegral ℂ _ _
  have real (σ : ℂ ≃ₐ[ℚ] ℂ) (a : L) : conj (σ (d a)) = σ (d a) :=
    sphericalDimension_galois_real _ r.isSpherical σ _
  rw [eq,mul_inv]
  refine ⟨((int j).map τ.toRingHom.toIntAlgHom).mul (int i),?_,fun σ => ?_⟩
  · rw [← map_inv₀]
    exact ((h.inverse_dimension B j).map τ.toRingHom.toIntAlgHom).mul (h.inverse_dimension B i)
  · rw [map_mul,map_mul,real,show conj (σ (τ (d j))) = σ (τ (d j)) from real (τ.trans σ) j]


theorem fixed_square (i : L) (a : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (d i ^ 2) = d i ^ 2) :
    ∀ Y, Centralizes i.rep Y := by
  have e : D = d i ^ 2 * D := by
    conv_lhs => rw [← B.norm_row r i]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨σ,w⟩ := h.link j
    rw [h.real,sMatrix_swap r i j,w,← sq,mul_pow,← map_pow,a]
  have t := mul_right_cancel₀ (total_ne_zero r) ((one_mul _).trans e)
  have q := h.squares B (i := u) (j := i) (by rw [ribbonDimension_vacuum,one_pow,t])
  rw [B.vacuum] at q
  exact (B.center i).mpr (q.imp Eq.symm Eq.symm)

theorem integral_square (i : L) {z : ℤ} (a : d i ^ 2 = z) :
    i = u ∨ i = B.f :=
  (B.center i).mp (h.fixed_square B i (fun σ => by rw [a,map_intCast]))

end Moves

end CatLib.Transitive
