/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:31:49 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenField
public import CatLib.FusionCategory.SmallGlobal.Quadratic

/-! # The fundamental discriminant in spherical dimension ten -/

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
open QuadraticCharacter
local notation "R" => Real.sqrt 5
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

include hs in
theorem ten_radical (dim : (∑ i, d i ^ 2) = (10:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    K = field P ∧ ∃ τ : ℂ ≃+* ℂ, τ F ≠ F ∧
      ∀ x : ℂ, x ∈ K → IsIntegral ℤ x → Nonempty (IntegerCoordinates 5 x (τ x)) := by
  have le : K ≤ field P := adjoin_simple_le_iff.mpr
    (globalFPDim_mem_sphericalDimensionField P hs _ (mem P))
  have two' := ten_field P hs dim nw
  have two : Module.finrank ℚ K = 2 := by
    rw [← degree_finrank (of_perron (C := C)).dn.choose]
    obtain ⟨lo,dv,_⟩ := bounds P hs (by decide : 0 < 10) (by simpa) nw
    have := Nat.le_of_dvd (Module.finrank_pos (M := field P)) dv
    omega
  have eq : K = field P := eq_of_le_of_finrank_eq le (two.trans two'.symm)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by omega)
  have irr : ¬ ∃ q : ℚ, (q:ℝ) = D := by
    rintro ⟨q,e⟩
    exact nw (rational_globalFPDim_iff.mp ⟨q,e.symm⟩)
  have memF : F ∈ K := mem_adjoin_simple_self ℚ _
  obtain ⟨τ,move,pair⟩ := quadratic_embedding_pair K two memF (by
    rintro ⟨q,h⟩
    exact irr ⟨q,by exact_mod_cast h⟩)
  obtain ⟨y,py,hy⟩ := real_perron (C := C) τ
  have lt : y < D := by
    have h := perron_house (C := C) τ
    rw [hy,Complex.norm_real,Real.norm_of_nonneg py.le] at h
    exact lt_of_le_of_ne h fun e => move (hy.trans (by rw [e]))
  obtain ⟨m,big,sf,rm,anti⟩ := exists_squarefree_radical pair lt memF
    (of_perron (C := C)).dn.choose hy irr
  have diff : place P (AlgEquiv.refl) ≠ place P τ.toRatAlgEquiv := fun h =>
    move (DFunLike.congr_fun h.symm (⟨_,le memF⟩ : field P))
  have orth : ∑ i, d i * τ (d i) = 0 := places_orthogonal P hs _ _ diff
  have dim' : ∑ i, τ (d i)^2 = 10 := by simpa [map_ofNat] using congrArg τ dim
  have dv := trace_dvd_of_conjugate_rows pair sf big rm anti d
    (fun i => eq.symm ▸ mem P i) (fun i => pivotalDimension_isIntegral ℂ P i.rep)
    orth (a := 20) (by rw [dim,dim'];norm_num)
  have disc : fundamentalDiscriminant m = 5 := by
    have small : m ≤ 20 := by
      have := Nat.le_of_dvd (by decide : 0 < 20) dv
      unfold fundamentalDiscriminant at this
      split at this <;> omega
    interval_cases m <;> first | rfl | contradiction
  refine ⟨eq,τ,move,fun _ xm xi => ?_⟩
  rw [← disc]
  exact integerCoordinates pair sf big rm anti xm xi

end CatLib.SmallGlobal
