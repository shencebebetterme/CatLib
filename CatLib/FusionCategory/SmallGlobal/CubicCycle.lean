/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:55:43 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicField
public import CatLib.NumberTheory.CyclotomicIntegerCriterion

/-! # Trace coordinates for a generator of the cubic field -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
local notation "E" => field P →ₐ[ℚ] ℂ
variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (9:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include hs dim nw

theorem nine_cycle :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ F ≠ F ∧ σ (σ F) ≠ F ∧
      (∀ x ∈ field P, σ (σ (σ x)) = x) ∧
      ∀ x ∈ field P, IsIntegral ℤ x → ∃ m : ℤ, x + σ x + σ (σ x) = 3 * m := by
  obtain ⟨_,three,n,le⟩ := nine_field P hs dim nw
  have root := stdAddChar_one_primitive (3^(n+1))
  rw [indicatorValueField_eq_adjoin_root root] at le
  let := isAbelianGalois_of_le_cyclotomic root le
  have move : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ F ≠ F := by
    by_contra! fix
    obtain ⟨m,e⟩ := integer_of_fixed_complex (of_perron (C:=C)).dn.choose fix
    exact nw ⟨m,by exact_mod_cast e.symm⟩
  obtain ⟨σ,ne⟩ := move
  have cycle (x) (hx : x ∈ field P) : σ (σ (σ x)) = x := by
    let f := AlgEquiv.restrictNormalHom («F» := ℚ) (K₁ := ℂ) (field P)
    have e : f (σ ^ 3) = 1 := by
      rw [map_pow,← three,← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    let y : field P := ⟨x,hx⟩
    have l : (f (σ^3) y : ℂ) = (σ^3) y := AlgEquiv.restrictNormal_commutes (σ^3) (field P) y
    rw [e,show 3 = 1+1+1 from rfl,pow_succ,pow_succ,pow_one,AlgEquiv.mul_apply,
      AlgEquiv.mul_apply] at l
    exact l.symm
  have memF : F ∈ field P := globalFPDim_mem_sphericalDimensionField P hs _ (mem P)
  have ne2 : σ (σ F) ≠ F := by
    intro h
    have e := cycle _ memF
    rw [h] at e
    exact ne e
  refine ⟨σ,ne,ne2,cycle,?_⟩
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![AlgEquiv.refl,σ,σ*σ]
  let f (i : Fin 3) := (τ i).toAlgHom.comp (field P).val
  have inj : Function.Injective f := by
    intro i j h
    have e : τ i F = τ j F := DFunLike.congr_fun h (⟨_,memF⟩ : field P)
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [τ] at e; exact False.elim (by first | exact ne e | exact ne e.symm | exact ne2 e | exact ne2 e.symm))
  let π : Fin 3 ≃ (E) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by rw [Fintype.card_fin,AlgHom.card,three]⟩)
  intro x hx ix
  obtain ⟨m,e⟩ := nine_trace P hs dim nw (fun j => τ (π.symm j))
    (fun j y => DFunLike.congr_fun (π.apply_symm_apply j) y) hx ix
  refine ⟨m,?_⟩
  rw [← Equiv.sum_comp π] at e
  simpa [τ,Fin.sum_univ_three,add_assoc] using e

end CatLib.SmallGlobal
