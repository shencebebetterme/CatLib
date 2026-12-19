/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:18:20 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperRows

/-! # The field of values and Galois conjugates of a super-modular dimension -/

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

open IntermediateField

namespace OddLine

variable (r) in
/-- A conjugate of the dimension character is determined by one value per
pair, since the dimension of the odd line is fixed by every automorphism. -/
theorem degree_le : Module.finrank ℚ (columnField r u) ≤ Fintype.card B.Label := by
  let χ := hopfLinkCharacter r (fusionUnitClass ℂ)
  let K := CharacterOrbit.fieldOfValues (simpleBasis ℂ) χ
  have eq : K = columnField r u := by
    simp only [K,χ,CharacterOrbit.fieldOfValues,columnField,hopf]
  let := CharacterOrbit.finite (simpleBasis ℂ) χ
  obtain ⟨σ,inj⟩ := CharacterOrbit.orbit (simpleBasis ℂ) χ
  let ext : (B.Label → ℂ) →ₗ[ℂ] (L → ℂ) := {
    toFun := fun x i => if hi : B.chosen i then x ⟨i,hi⟩ else
      d B.f * x ⟨B.flip i,(B.complementary i).mpr hi⟩
    map_add' := by intro x y;funext i;split <;> simp [*,mul_add]
    map_smul' := by intro z x;funext i;split <;> simp [*,mul_left_comm] }
  have a : LinearIndependent ℂ (fun j : K →ₐ[ℚ] ℂ => fun i : B.Label => σ j (d i.val)) := by
    apply LinearIndependent.of_comp ext
    have l := characterRows_linearIndependent (simpleBasis ℂ) _ inj
    change LinearIndependent ℂ (fun j : K →ₐ[ℚ] ℂ => fun i => σ j (χ (simpleBasis ℂ i))) at l
    simp only [χ,Transitive.vacuum] at l
    convert l using 1
    funext j i
    have f : σ j (d B.f) = d B.f := by rcases B.sign r with e|e <;> simp [e]
    simp only [Function.comp_apply,ext,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rfl
    rw [B.dimension,map_mul,f,← mul_assoc,← sq,sq_eq_one_iff.mpr (B.sign r),one_mul]
  rw [← eq,← AlgHom.card ℚ K ℂ]
  simpa using a.fintype_card_le_finrank

end OddLine

namespace Moves
include h B

theorem degree_lower :
    Fintype.card B.Label ≤ Module.finrank ℚ ℚ⟮D⟯ := by
  let K := ℚ⟮D⟯
  let := columnField_finite r u
  have le : K ≤ columnField r u := IntermediateField.adjoin_simple_le_iff.mpr Action.global_mem
  let := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion le).injective
  rw [← AlgHom.card ℚ K ℂ]
  choose σ _ e using h.row B
  let ρ (i : B.Label) := (σ i.val).toAlgHom.comp K.val
  apply Fintype.card_le_of_injective ρ
  intro i j eq
  have a : σ i.val D = σ j.val D := DFunLike.congr_fun eq (IntermediateField.AdjoinSimple.gen ℚ D)
  rw [e,e,div_eq_mul_inv,div_eq_mul_inv] at a
  have q := h.squares B (inv_injective (mul_left_cancel₀ (total_ne_zero r) a))
  exact Subtype.ext (q.resolve_right (B.distinct i j))

theorem field : ℚ⟮D⟯ = columnField r u := by
  let := columnField_finite r u
  have le : ℚ⟮D⟯ ≤ columnField r u := IntermediateField.adjoin_simple_le_iff.mpr Action.global_mem
  exact IntermediateField.eq_of_le_of_finrank_le le ((B.degree_le r).trans (h.degree_lower B))

theorem degree : Module.finrank ℚ (columnField r u) = Fintype.card B.Label :=
  le_antisymm (B.degree_le r) (by rw [← h.field B]; exact h.degree_lower B)

theorem exhaustive (τ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ i : L, τ D = D / d i ^ 2 := by
  let K := columnField r u
  let := columnField_finite r u
  choose σ _ e using h.row B
  let ρ (i : B.Label) := (σ i.val).toAlgHom.comp K.val
  have inj : Function.Injective ρ := by
    intro i j eq
    have a : σ i.val D = σ j.val D := DFunLike.congr_fun eq (⟨D,Action.global_mem⟩ : K)
    rw [e,e,div_eq_mul_inv,div_eq_mul_inv] at a
    have q := h.squares B (inv_injective (mul_left_cancel₀ (total_ne_zero r) a))
    exact Subtype.ext (q.resolve_right (B.distinct i j))
  have size : Fintype.card B.Label = Fintype.card (K →ₐ[ℚ] ℂ) :=
    (h.degree B).symm.trans (AlgHom.card ℚ K ℂ).symm
  obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨inj,size⟩).2
    (τ.toAlgHom.comp K.val)
  exact ⟨i.val,(DFunLike.congr_fun hi.symm (⟨D,Action.global_mem⟩ : K)).trans (e _)⟩

end Moves

end CatLib.Transitive
