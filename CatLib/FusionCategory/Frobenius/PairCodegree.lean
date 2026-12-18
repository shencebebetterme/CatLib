/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:00:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCharacter
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees

/-! # The complementary formal codegree in weakly integral categories -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C

theorem pair_fp_mass {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y}) :
    fusionGlobalFPDim (C := C) ℂ = 2 * (f x ^ 2 + f y ^ 2) := by
  let := fusionUniversalGradingGroup_finite ℂ C
  let := Fintype.ofFinite (fusionUniversalGradingGroup ℂ C)
  rw [Nat.card_eq_fintype_card] at two
  have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  have hf := fusionUniversalGrading_faithful ℂ C
  rw [fusionGlobalFPDim_eq_basedRing,(B).globalFPDim_eq_card_mul_neutral (γ) hu hf,two,
    ← (B).componentFPDim_eq_neutral (γ) hu hf ((γ).degree x)]
  norm_num
  rw [BasedRingData.componentFPDim,← add_sum_erase _ _ (mem_univ x),
    sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  · have dy : (γ).degree y = (γ).degree x := by
      rw [first_piece] at pair
      exact (show y ∈ {i | (γ).degree i = (γ).degree x} by rw [pair]; simp)
    simp [dy,f,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
    rfl
  intro k hk ky
  split
  · rename_i h
    have mem : k ∈ piece C 1 x := by rw [first_piece]; exact h
    rw [pair] at mem
    exact ((show k = x ∨ k = y from mem).elim (mem_erase.mp hk).1 ky).elim
  rfl

theorem pair_index_integral {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    IsIntegral ℤ ((f y ^ 2 / pairEigenvalue x y : ℝ) : ℂ) := by
  obtain ⟨χ,_,_,code⟩ := pair_character two odd ne pair sd
  obtain ⟨s,h⟩ := pseudoUnitary_of_weaklyIntegral weak
  have hi := intrinsicDimension_div_ordinaryCodegree s χ
  rw [h,pair_fp_mass two ne pair,code,← Complex.ofReal_div] at hi
  have eq : 2 * (f x ^ 2 + f y ^ 2) / (2 * (1 + (f x / f y)^2) * pairEigenvalue x y) =
      f y ^ 2 / pairEigenvalue x y := by
    have hy := pos y
    have he := eigenvalue_pos two odd ne pair sd
    field_simp
    ring
  rwa [eq] at hi

theorem character_bound (χ : GrothendieckRing C →+* ℂ) (i : I) :
    ‖χ (GrothendieckRing.of i.rep)‖ ≤ f i := by
  let m (a b c : I) := fusionMultiplicity ℂ a.rep b.rep c.rep
  obtain ⟨positive,ordinary⟩ := fusionFPDim_simple_character (C := C)
  apply SignedDimension.norm_le m (fun a b c => (m a b c : ℤ)) _ (fun _ _ _ => by simp)
    positive ordinary (fun a => χ (GrothendieckRing.of a.rep)) ⟨fusionUnitClass ℂ,?_⟩ _ i
  · rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
    exact one_ne_zero
  · intro a b
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [m,fusionMultiplicity,zsmul_eq_mul]

theorem pair_bounds {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ) :
    Real.sqrt (pairEigenvalue x y) ≤ f x ∧
    f x / f y * Real.sqrt (pairEigenvalue x y) ≤ f y := by
  obtain ⟨χ,hx,hy,_⟩ := pair_character two odd ne pair sd
  have a := character_bound χ x
  have b := character_bound χ y
  rw [hx,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at a
  rw [hy,Complex.norm_real,Real.norm_eq_abs,neg_mul,abs_neg,
    abs_of_nonneg (mul_nonneg (div_pos (pos x) (pos y)).le (Real.sqrt_nonneg _))] at b
  exact ⟨a,b⟩

end Perron
end CatLib.Frobenius.Tower
