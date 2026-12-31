/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:35:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralProducts

/-! # Normalization by the real weight operator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

theorem eigen_ne (u : IsUnit S) (h : S.HasEigenvalue a) : a ≠ 0 := by
  obtain ⟨v,hv,n⟩ := h.exists_hasEigenvector
  intro e
  apply n
  apply ((End.isUnit_iff _).mp u).1
  rw [End.mem_eigenspace_iff.mp hv,e,zero_smul,map_zero]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

theorem radial_unit (u : IsUnit S) : IsUnit (radial S) := by
  have onto : Surjective (radial S) := by
    refine cases S (fun v => v ∈ LinearMap.range (radial S)) ?_ (Submodule.zero_mem _)
      (fun x y => Submodule.add_mem _)
    intro a x h
    by_cases n : x = 0
    · rw [n]; exact Submodule.zero_mem _
    have m : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eigen_ne u (value h n)))
    exact ⟨(‖a‖ : ℂ)⁻¹ • x,by rw [map_smul,radial_apply h,inv_smul_smul₀ m]⟩
  exact (End.isUnit_iff _).mpr ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩

theorem scale {D : End ℂ V} (d : D * radial S = 1) (m : (‖a‖ : ℂ) ≠ 0)
    (h : x ∈ S.maxGenEigenspace a) : D x = (‖a‖ : ℂ)⁻¹ • x := by
  calc
    D x = (‖a‖ : ℂ)⁻¹ • D ((‖a‖ : ℂ) • x) := by rw [map_smul,inv_smul_smul₀ m]
    _ = _ := by rw [← radial_apply h,← End.mul_apply,d,End.one_apply]

theorem shifted {D : End ℂ V} (d : D * radial S = 1) (m : (‖a‖ : ℂ) ≠ 0)
    (h : x ∈ S.maxGenEigenspace a) :
    x ∈ (S * D).maxGenEigenspace ((‖a‖ : ℂ)⁻¹ * a) := by
  obtain ⟨k,hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp h
  clear h
  induction k generalizing x with
  | zero =>
    rw [pow_zero,End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    have t := ih (x := (S - a • 1) x) (by rw [← End.mul_apply,← pow_succ,hk])
    have h' : x ∈ S.maxGenEigenspace a := (End.mem_maxGenEigenspace _ _ _).mpr ⟨_,hk⟩
    apply step
    rw [LinearMap.sub_apply,End.mul_apply,scale d m h',map_smul,LinearMap.smul_apply,
      End.one_apply,mul_smul,← smul_sub]
    exact Submodule.smul_mem _ _ t

/-- The same normalization works on all frames with equal real weight operators. -/
theorem normalize {D : End ℂ V} (u : IsUnit S) (d : D * radial S = 1) :
    radial (S * D) = 1 := by
  apply LinearMap.ext
  refine cases S (fun x => radial (S * D) x = (1 : End ℂ V) x) ?_ (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy])
  intro a x h
  by_cases n : x = 0
  · simp [n]
  have z := norm_ne_zero_iff.mpr (eigen_ne u (value h n))
  rw [radial_apply (shifted d (Complex.ofReal_ne_zero.mpr z) h),norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ z,Complex.ofReal_one,
    one_smul,End.one_apply]

end Spectrum

end CatLib.Frobenius.Growth
