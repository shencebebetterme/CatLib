/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:12:50 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Ramification

/-! # The only quadratic Perron field in global dimension eight -/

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
local notation "R" => Real.sqrt 2
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

theorem fp_degree (τ : ℂ ≃+* ℂ) :
    dualCodegree (τ.toRingHom.comp f) = τ F := by
  have pos (i : L) : 0 < fusionFPCharacter ℂ (GrothendieckRing.of i.rep) := by
    rw [fusionFPCharacter_of]
    exact fusionFPDim_rep_pos ℂ i
  have h : dualCodegree f = F := by
    rw [ModularDimension.globalFPDim_of_character (fusionFPCharacter ℂ) pos]
    simp [dualCodegree,ModularDimension.character_rightDual _ pos,pow_two]
  rw [← h]
  simp [dualCodegree]

theorem real_perron (τ : ℂ ≃+* ℂ) : ∃ y : ℝ, 0 < y ∧ τ F = y := by
  rw [← fp_degree]
  refine ⟨_,dualCodegree_positive (τ.toRingHom.comp f),?_⟩
  rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]

theorem perron_int (i : L) : IsIntegral ℤ (v i) := by
  let := Module.Finite.of_basis (simpleBasis (C := C) ℂ)
  simpa using (IsIntegral.of_finite ℤ (GrothendieckRing.of i.rep)).map
    (f).toIntAlgHom

omit [Fintype (SimpleClass C)] in
theorem root_two_coordinates {x : ℂ} {τ : ℂ ≃+* ℂ}
    [FiniteDimensional ℚ K]
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    (rm : (R : ℂ) ∈ K) (anti : τ (R:ℂ) = -(R:ℂ))
    (xm : x ∈ K) (xi : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = (a:ℂ) + b*(R:ℂ) ∧ τ x = (a:ℂ) - b*(R:ℂ) := by
  obtain ⟨t,b,ht,hb,par⟩ := (integerCoordinates pair Nat.prime_two.squarefree
    (by decide) (by simpa using rm) (by simpa using anti) xm xi).some
  norm_num [fundamentalDiscriminant] at par hb
  have r8 : Real.sqrt 8 = 2*R := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have et : (t:ℂ) = 2*((t/2:ℤ):ℂ) := by exact_mod_cast (show t = 2*(t/2) by omega)
  rw [r8,Complex.ofReal_mul,Complex.ofReal_ofNat] at hb
  refine ⟨t/2,b,?_,?_⟩
  · linear_combination (hb - ht + et)/2
  · linear_combination (-hb - ht + et)/2

include hs in
theorem eight_radical (dim : (∑ i, d i ^ 2) = (8:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ τ : ℂ ≃+* ℂ, τ F ≠ F ∧
      ∀ x : ℂ, x ∈ K → IsIntegral ℤ x →
        ∃ a b : ℤ, x = (a:ℂ) + b*(R:ℂ) ∧ τ x = (a:ℂ) - b*(R:ℂ) := by
  obtain ⟨two,n,le⟩ := eight_field P hs dim nw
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
  have dv := radical_dvd two le (by omega : 0 < m) sf rm τ anti
  obtain ⟨b,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have small : b ≤ 1 := by
    by_contra! h
    exact (Nat.squarefree_iff_prime_squarefree.mp sf _ Nat.prime_two)
      (by rw [eq]; exact pow_dvd_pow _ h)
  have em : m = 2 := by interval_cases b <;> norm_num at eq <;> omega
  rw [em] at rm anti
  exact ⟨τ,move,fun _ => root_two_coordinates pair (by simpa using rm) (by simpa using anti)⟩

end CatLib.SmallGlobal
