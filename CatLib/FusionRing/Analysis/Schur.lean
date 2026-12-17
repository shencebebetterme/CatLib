/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:19:00 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Spectrum

/-! # The character table test for dual Schur positivity

The test uses the full table only for sufficiency. Each triple sum is
the eigenvalue of a dual product of two positive character vectors.
Compare Liu, Palcoux and Wu, *Fusion bialgebras and Fourier analysis*,
Corollary 8.5. We conjugate the first two rows, equivalently the whole sum
in the convention with only the last row conjugated.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct ComplexOrder Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (hu : B.IsUnital)
local notation "V" => ℂ ⊗[ℤ] A

/-- Dual Schur positivity for the canonical fusion bialgebra of `B`. -/
def HasDualSchur (hu : B.IsUnital) : Prop :=
  let := B.integralStar
  let := complexStarModule (A := A)
  (B.fusionBialgebra hu).DualSchur

/-- The triple-character obstruction `∑ᵢ conj(αᵢ βᵢ) γᵢ / dᵢ`. -/
def schurSum (α β γ : A →+* ℂ) : ℂ :=
  ∑ i, star (α (B.basis i)) * star (β (B.basis i)) * γ (B.basis i) /
    (B.fpDim (B.basis i) : ℂ)

/-- The eigenvalue in row `γ` of the product `vα ⋆ vβ`. -/
theorem character_dualConvolution (α β γ : A →+* ℂ) :
    complexCharacter γ (B.fourier hu ((B.fourier hu).symm (B.characterVector α) *
      (B.fourier hu).symm (B.characterVector β))) = B.schurSum α β γ := by
  rw [B.complexCharacter_sum,schurSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.dualConvolution_coeff,B.characterVector_coeff,B.characterVector_coeff,div_mul_eq_mul_div]

include hu in
/-- Each character vector is an algebraic square, even when the ring is
noncommutative and its one-dimensional characters do not form a full table. -/
theorem characterVector_positive (α : A →+* ℂ) :
    let := B.integralStar
    ∃ z : V, B.characterVector α = star z * z := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let v := B.characterVector α
  let c := Real.sqrt (B.rowMass α)
  have self : star v = v := by
    have ev (i : I) : star (α (B.basis i)) = α (B.basis (B.dual i)) :=
      (B.character_star hu α i).symm
    dsimp only [v,characterVector]
    rw [Module.Basis.equivFun_symm_apply,star_sum,← Equiv.sum_comp B.dual
      (fun i => star (α (B.basis i)) • (B.basis.baseChange ℂ) i)]
    simp only [star_smul,star_star,complex_star_basis,← ev,star_star]
  have eval (x : V) : B.complexTrace (x * v) = complexCharacter α x := by
    rw [B.complexCharacter_sum]
    conv => lhs; rw [← (B.basis.baseChange ℂ).sum_repr x]
    rw [Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,map_smul,smul_eq_mul]
    congr 1
    dsimp only [v,characterVector]
    rw [Module.Basis.equivFun_symm_apply,Finset.mul_sum,map_sum]
    simp only [mul_smul_comm,map_smul,complexTrace_mul_basis,smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single (B.dual i)]
    · rw [B.dual_involutive i,ite_eq_left rfl,B.character_star hu,star_star]
    · intro j _ ne
      exact ite_eq_right fun eq => ne (by rw [eq,B.dual_involutive j])
    · simp
  have v2 : v*v = (B.rowMass α : ℂ) • v := by
    let w := v*v - (B.rowMass α : ℂ) • v
    have zero (x : V) : B.complexTrace (x * w) = 0 := by
      dsimp only [w]
      rw [mul_sub,map_sub,← mul_assoc,eval,map_mul,mul_smul_comm,map_smul,eval]
      have h : complexCharacter α v = (B.rowMass α : ℂ) := by
        rw [show v = _ from rfl,B.evaluate_characterVector hu,ite_eq_left rfl]
      rw [h,smul_eq_mul,mul_comm,sub_self]
    by_contra ne
    obtain ⟨a,p,h⟩ := B.complexTrace_positive.2.2 (star w)
      (by simpa [w,self] using sub_ne_zero.mpr ne)
    rw [star_star,zero] at h
    exact (Complex.ofReal_ne_zero.mpr p.ne') h.symm
  refine ⟨(c⁻¹ : ℂ) • v,?_⟩
  have cp : c ≠ 0 := (Real.sqrt_pos.mpr (B.rowMass_pos hu α)).ne'
  have sq : (B.rowMass α : ℂ) = (c : ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (B.rowMass_pos hu α).le]
  rw [star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,self,smul_mul_assoc,
    mul_smul_comm,v2,smul_smul,smul_smul,sq]
  rw [show (c : ℂ)⁻¹ * (c : ℂ)⁻¹ * (c : ℂ)^2 = 1 by
    have := Complex.ofReal_ne_zero.mpr cp
    field_simp,one_smul]

/-- A negative triple excludes dual Schur positivity for any fusion ring. -/
theorem schurSum_nonneg (h : B.HasDualSchur hu) (α β γ : A →+* ℂ) :
    0 ≤ B.schurSum α β γ := by
  let := B.integralStar
  obtain ⟨x,hx⟩ := B.characterVector_positive hu α
  obtain ⟨y,hy⟩ := B.characterVector_positive hu β
  obtain ⟨z,hz⟩ := h x y
  rw [← B.character_dualConvolution hu,hx,hy]
  change B.fourier hu ((B.fourier hu).symm (star x * x) *
    (B.fourier hu).symm (star y * y)) = star z * z at hz
  rw [hz,map_mul,B.complexCharacter_star hu,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- On a full character table the triple inequalities are also sufficient. -/
theorem dualSchur_iff (χ : I → A →+* ℂ) (inj : Function.Injective χ) :
    B.HasDualSchur hu ↔ ∀ a b c, 0 ≤ B.schurSum (χ a) (χ b) (χ c) := by
  let := B.integralStar
  refine ⟨fun h a b c => B.schurSum_nonneg hu h _ _ _,fun h x y => ?_⟩
  apply (B.positive_iff_character hu χ inj _).mpr
  intro c
  change 0 ≤ complexCharacter (χ c) (B.fourier hu ((B.fourier hu).symm (star x * x) *
    (B.fourier hu).symm (star y * y)))
  have pos (z : V) (a : I) :
      0 ≤ complexCharacter (χ a) (star z * z) / (B.rowMass (χ a) : ℂ) := by
    have p := (B.positive_iff_character hu χ inj (star z * z)).mp ⟨z,rfl⟩ a
    rw [div_eq_mul_inv,← Complex.ofReal_inv]
    exact _root_.mul_nonneg p (Complex.zero_le_real.mpr (inv_nonneg.mpr (B.rowMass_pos hu _).le))
  rw [B.character_expansion hu χ inj (star x * x),B.character_expansion hu χ inj (star y * y)]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    B.character_dualConvolution,smul_eq_mul]
  refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => ?_
  exact _root_.mul_nonneg (pos y b) (_root_.mul_nonneg (pos x a) (h a b c))

end CatLib.BasedRingData
