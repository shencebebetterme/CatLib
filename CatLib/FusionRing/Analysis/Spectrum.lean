/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:17:11 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Fourier
public import CatLib.FusionRing.CharacterColumns

/-! # The positive cone of the complexified commutative fusion ring

For a full character table we diagonalize the algebra in the character
basis. This identifies positive elements `z* z` with elements whose
character values are nonnegative real numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped TensorProduct ComplexOrder Classical ComplexConjugate

variable {I A : Type*} [Fintype I] [Ring A]
local notation "V" => ℂ ⊗[ℤ] A

/-- Scalar extension of a character, `χ(z ⊗ x) = z χ(x)`. -/
def complexCharacter (χ : A →+* ℂ) : V →ₐ[ℂ] ℂ := AlgHom.liftEquiv ℤ ℂ A ℂ χ.toIntAlgHom

namespace BasedRingData
variable (B : BasedRingData I A) (hu : B.IsUnital)
local notation "b" => B.basis.baseChange ℂ

/-- The squared norm of a row is its formal codegree. -/
def rowMass (χ : A →+* ℂ) : ℝ := ∑ i, ‖χ (B.basis i)‖ ^ 2

include hu in
theorem rowMass_pos (χ : A →+* ℂ) : 0 < B.rowMass χ := by
  obtain ⟨e,he⟩ := hu
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨e,Finset.mem_univ _,by simp [he]⟩

include hu in
/-- Every complex character of a fusion ring respects the involution. -/
theorem character_star (χ : A →+* ℂ) (i : I) :
    χ (B.basis (B.dual i)) = star (χ (B.basis i)) := by
  let := B.integralStar
  let ψ : A →+* ℂ := {
    toFun x := star (χ (star x))
    map_one' := by simp
    map_zero' := by simp
    map_add' := by intros; simp
    map_mul' := by intros; simp [mul_comm] }
  have eq : χ = ψ := by
    by_contra ne
    have h := B.character_orthogonality χ ψ ne
    have starb (j : I) : star (B.basis j) = B.basis (B.dual j) := B.anti_basis j
    have he (j : I) : ψ (B.basis (B.dual j)) = star (χ (B.basis j)) := by
      change star (χ (star _)) = _
      rw [← starb,star_star]
    simp_rw [he,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
    exact (Complex.ofReal_ne_zero.mpr (B.rowMass_pos hu χ).ne') (by
      rw [rowMass,Complex.ofReal_sum]; exact h)
  exact (DFunLike.congr_fun eq (B.basis (B.dual i))).trans (by
    change star (χ (star (B.basis (B.dual i)))) = _
    rw [show star (B.basis (B.dual i)) = B.basis (B.dual (B.dual i)) from B.anti_basis _,
      B.dual_involutive i])

omit [Fintype I] in
theorem complexCharacter_basis (χ : A →+* ℂ) (i : I) :
    complexCharacter χ (b i) = χ (B.basis i) := by
  simp [complexCharacter,Module.Basis.baseChange_apply]

theorem complexCharacter_sum (χ : A →+* ℂ) (x : V) :
    complexCharacter χ x = ∑ i, (b).repr x i * χ (B.basis i) := by
  conv => lhs; rw [← (b).sum_repr x]
  simp only [map_sum,map_smul,complexCharacter_basis,smul_eq_mul]

include hu in
theorem complexCharacter_star (χ : A →+* ℂ) (x : V) :
    let := B.integralStar
    complexCharacter χ (star x) = star (complexCharacter χ x) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  rw [← (b).sum_repr x]
  simp only [star_sum,star_smul,complex_star_basis,map_sum,map_smul,complexCharacter_basis,
    B.character_star hu,smul_eq_mul,star_mul,mul_comm]

/-- The unnormalized spectral projection attached to `χ` has coefficients
`conj(χ(bᵢ))` and its nonzero eigenvalue is the row mass. -/
def characterVector (χ : A →+* ℂ) : V :=
  (b).equivFun.symm (fun i => star (χ (B.basis i)))

theorem characterVector_coeff (χ : A →+* ℂ) (i : I) :
    (b).repr (B.characterVector χ) i = star (χ (B.basis i)) :=
  congrFun ((b).equivFun.apply_symm_apply _) i

include hu in
theorem evaluate_characterVector (χ ψ : A →+* ℂ) :
    complexCharacter ψ (B.characterVector χ) = if χ = ψ then (B.rowMass χ : ℂ) else 0 := by
  rw [B.complexCharacter_sum]
  simp_rw [B.characterVector_coeff]
  split_ifs with h
  · subst ψ
    simp [rowMass,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  · simp_rw [← B.character_star hu]
    simpa only [mul_comm] using B.character_orthogonality ψ χ (Ne.symm h)

variable (χ : I → A →+* ℂ) (inj : Function.Injective χ)
include hu inj

/-- Fourier inversion in the spectrum of the fusion algebra. -/
theorem character_expansion (x : V) :
    x = ∑ a, (complexCharacter (χ a) x / (B.rowMass (χ a) : ℂ)) • B.characterVector (χ a) := by
  obtain ⟨e,he⟩ := hu
  apply (b).repr.injective
  ext i
  simp only [map_sum,Finset.sum_apply',map_smul,Finsupp.smul_apply,smul_eq_mul,
    characterVector_coeff,B.complexCharacter_sum,Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  have term (j : I) :
      ∑ a, (b).repr x j * χ a (B.basis j) / (B.rowMass (χ a) : ℂ) * star (χ a (B.basis i)) =
      (b).repr x j * (if i = j then 1 else 0) := by
    rw [← B.character_column_orthogonality χ inj (fun a => B.character_star ⟨e,he⟩ (χ a)) e he i j,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by unfold rowMass; ring
  simp_rw [term]
  simp

theorem complexCharacter_ext {x y : V}
    (h : ∀ a, complexCharacter (χ a) x = complexCharacter (χ a) y) : x = y := by
  rw [B.character_expansion hu χ inj x,B.character_expansion hu χ inj y]
  simp_rw [h]

/-- The algebraic positive cone is exactly the pointwise positive spectrum. -/
theorem positive_iff_character (x : V) :
    let := B.integralStar
    (∃ z : V, x = star z * z) ↔ ∀ a, 0 ≤ complexCharacter (χ a) x := by
  let := B.integralStar
  dsimp only
  constructor
  · rintro ⟨z,rfl⟩ a
    rw [map_mul,B.complexCharacter_star hu,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  · intro h
    let t a := Real.sqrt (complexCharacter (χ a) x).re
    let z := ∑ a, ((t a : ℂ) / (B.rowMass (χ a) : ℂ)) • B.characterVector (χ a)
    have ev (a) : complexCharacter (χ a) z = t a := by
      have nz := Complex.ofReal_ne_zero.mpr (B.rowMass_pos hu (χ a)).ne'
      simp [z,map_sum,B.evaluate_characterVector hu,inj.eq_iff,mul_ite,nz]
    refine ⟨z,B.complexCharacter_ext hu χ inj fun a => ?_⟩
    rw [map_mul,B.complexCharacter_star hu,ev,Complex.star_def,Complex.conj_ofReal,← sq,
      ← Complex.ofReal_pow,Real.sq_sqrt (Complex.nonneg_iff.mp (h a)).1]
    exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h a)

end BasedRingData
end CatLib
