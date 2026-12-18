/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:34:44 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Substitution
public import CatLib.FusionCategory.Signature.Perron
public import CatLib.Models.WZW.SymplecticFour.Local

/-! # Galois signatures of the odd orthogonal WZW models -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory FusionCenter DynkinType Signature
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

/-- The Perron dimension formula for every WZW model, including level zero. -/
theorem quantumModel_global (t : DynkinType) (k : ℕ) :
    fusionGlobalFPDim (C := W t k) ℂ = t.globalDimension k := by
  rw [fusionGlobalFPDim_numbering ℂ (quantumModel t k).labels,globalDimension]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Complex.ofReal_injective ?_)
  exact (quantumModel_positive t k ((quantumModel t k).labels i)).symm.trans
    (quantumModel_qdim t k i)

def quantumClass (t : DynkinType) (k : ℕ) : WittGroup ℂ :=
  Witt.classOf (Witt.ofCategory ℂ (W t k) (quantumModel t k).nondegenerate)

theorem quantum_signature (t : DynkinType) (k : ℕ) (σ : ℂ ≃+* ℂ) :
    fp σ (quantumClass t k) = value σ ((t.vacuumEntry k (Weight.vacuum t k) : ℂ)^2) := by
  let x := t.vacuumEntry k (Weight.vacuum t k)
  have pos : Positive (t.globalDimension k : ℂ) := by
    rw [← quantumModel_global]
    exact perron _
  have mul : (t.globalDimension k : ℂ) * (x:ℂ)^2 = 1 := by
    exact_mod_cast t.globalDimension_mul k
  have p : Positive ((x:ℂ)^2) := by
    rw [eq_inv_of_mul_eq_one_right mul]
    intro τ
    obtain ⟨y,hy,e⟩ := pos τ
    exact ⟨_,inv_pos.mpr hy,by rw [map_inv₀,e,Complex.ofReal_inv]⟩
  rw [quantumClass,fp_class]
  change value σ (fusionGlobalFPDim (C := W t k) ℂ) = value σ ((x:ℂ)^2)
  rw [quantumModel_global]
  suffices value σ (t.globalDimension k) + value σ ((x:ℂ)^2) =
      value σ ((x:ℂ)^2) + value σ ((x:ℂ)^2) from add_right_cancel this
  rw [pos.add σ p,mul,p.add σ p,← pow_two,p.zero]
  simp [value,sign,root]

theorem root_sq_real {x : ℝ} (h : 0 < x) : root ((x:ℂ)^2) = (x:ℂ) := by
  rw [root,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq h.le]

theorem quantum_sign (t : DynkinType) (k : ℕ) (σ : ℂ ≃+* ℂ) {y : ℝ} (hy : y ≠ 0)
    (e : σ (t.vacuumEntry k (Weight.vacuum t k) : ℂ) = (y : ℂ)) :
    fp σ (quantumClass t k) = if 0 < y then 0 else Additive.ofMul (-1 : ℤˣ) := by
  rw [quantum_signature,value,sign,root_sq_real (vacuumEntry_pos _ _ _),map_pow,e]
  rcases hy.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,← neg_sq,← Complex.ofReal_neg,root_sq_real (neg_pos.mpr h),
      ite_eq_right (by exact fun a => (show y ≠ -y by linarith) (Complex.ofReal_injective a))]
  · rw [root_sq_real h,ite_eq_left h,ite_eq_left rfl]
    rfl

end CatLib.WZW
