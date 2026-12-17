/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:12:32 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Bialgebra
public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # Fourier analysis of a fusion ring

For a finite unital based ring `B`, put `dᵢ = FPdim(bᵢ)`. The atomic
projections of the function algebra have mass `dᵢ²`. Thus `F(δᵢ) = dᵢ bᵢ`
and the dual convolution has coefficients `xᵢ yᵢ / dᵢ`.
See Liu, Palcoux and Wu, *Fusion bialgebras and Fourier analysis*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct ComplexOrder Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (hu : B.IsUnital)
local notation "b" => B.basis.baseChange ℂ
local notation "d" => (fun i => B.fpDim (B.basis i))
local notation "V" => ℂ ⊗[ℤ] A

theorem weight_pos (i : I) : ∀ _ : B.IsUnital, 0 < B.fpDim (B.basis i) :=
  fun h => B.fpDim_basis_pos h (B.isTransitive_of_unital h) i

/-- Rescaling from function values to coefficients in the fusion basis. -/
def weightEquiv (hu : B.IsUnital) : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) where
  toFun f i := (d i : ℂ) * f i
  map_add' f g := by ext i : 1; exact mul_add _ _ _
  map_smul' a f := by ext i : 1; exact mul_left_comm _ _ _
  invFun x i := x i / (d i : ℂ)
  left_inv f := by
    funext i
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (B.weight_pos i hu).ne')
  right_inv x := by
    funext i
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (B.weight_pos i hu).ne')

/-- The Fourier isomorphism `F(f) = ∑ᵢ dᵢ fᵢ bᵢ`. -/
def fourier (hu : B.IsUnital) : (I → ℂ) ≃ₗ[ℂ] V :=
  (B.weightEquiv hu).trans (b).equivFun.symm

theorem fourier_apply (f : I → ℂ) : B.fourier hu f = ∑ i, ((d i : ℂ) * f i) • b i :=
  (b).equivFun_symm_apply _

theorem fourier_coeff (f : I → ℂ) (i : I) :
    (b).repr (B.fourier hu f) i = (d i : ℂ) * f i :=
  congrFun ((b).equivFun.apply_symm_apply (B.weightEquiv hu f)) i

theorem fourier_symm_apply (x : V) (i : I) :
    (B.fourier hu).symm x i = (b).repr x i / (d i : ℂ) := rfl

/-- The integral of a function is the weighted sum `∑ᵢ dᵢ² fᵢ`. -/
def weightedIntegral : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ i, (d i : ℂ) ^ 2 * f i
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum, mul_left_comm]

/-- Coefficients of a product in the complexified fusion algebra. -/
theorem complex_mul_coeff (x y : V) (k : I) :
    (b).repr (x*y) k = ∑ i, ∑ j, (b).repr x i * (b).repr y j * (B.coeff i j k : ℂ) := by
  have h (i j : I) : (b).repr (b i * b j) k = (B.coeff i j k : ℂ) := by
    simp [Module.Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,PositiveBasis.coeff]
  conv => lhs; rw [← (b).sum_repr x,← (b).sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,h,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The Schur property on the function side follows from nonnegative fusion
multiplicities, including for noncommutative fusion rings. -/
theorem fourier_schur (f g : I → ℂ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ (B.fourier hu).symm (B.fourier hu f * B.fourier hu g) := by
  intro k
  rw [fourier_symm_apply,complex_mul_coeff]
  have nn (i : I) : 0 ≤ (d i : ℂ) := Complex.zero_le_real.mpr (B.weight_pos i hu).le
  rw [div_eq_mul_inv]
  apply _root_.mul_nonneg _ (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr (B.weight_pos k hu).le))
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [fourier_coeff,fourier_coeff]
  exact _root_.mul_nonneg (_root_.mul_nonneg (_root_.mul_nonneg (nn i) (hf i))
    (_root_.mul_nonneg (nn j) (hg j))) (by
      rw [← Complex.ofReal_intCast,Complex.zero_le_real]
      exact_mod_cast (show 0 ≤ B.coeff i j k from B.mul_nonneg i j k))

/-- The opposite convolution multiplies the two coefficients and divides by `dᵢ`. -/
theorem dualConvolution_coeff (x y : V) (i : I) :
    (b).repr (B.fourier hu ((B.fourier hu).symm x * (B.fourier hu).symm y)) i =
      (b).repr x i * (b).repr y i / (d i : ℂ) := by
  rw [fourier_coeff,Pi.mul_apply,fourier_symm_apply,fourier_symm_apply]
  have n := Complex.ofReal_ne_zero.mpr (B.weight_pos i hu).ne'
  field_simp

omit [Fintype I] in
/-- Complex conjugation of coefficients also sends `bᵢ` to `bᵢ*`. -/
theorem complex_star_basis (i : I) :
    let := B.integralStar
    star (b i) = b (B.dual i) := by
  let := B.integralStar
  simp only [Module.Basis.baseChange_apply]
  rw [TensorProduct.star_tmul,star_one]
  exact congrArg (fun a => (1 : ℂ) ⊗ₜ[ℤ] a) (B.anti_basis i)

/-- The modular conjugation is `J(f)(i) = conj(f(i*))`. -/
theorem fourier_star (f : I → ℂ) :
    let := B.integralStar
    star (B.fourier hu f) = B.fourier hu (fun i => star (f (B.dual i))) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  rw [fourier_apply,fourier_apply,star_sum,← Equiv.sum_comp B.dual (fun i =>
    ((d i : ℂ) * star (f (B.dual i))) • b i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_smul,star_mul,complex_star_basis,B.dual_involutive i,B.fpDim_dual,
    Complex.star_def,Complex.conj_ofReal,mul_comm]

/-- Weighted Plancherel equality `τ(F(f)* F(g)) = ∑ᵢ dᵢ² conj(fᵢ) gᵢ`. -/
theorem fourier_plancherel (f g : I → ℂ) :
    let := B.integralStar
    B.complexTrace (star (B.fourier hu f) * B.fourier hu g) = B.weightedIntegral (star f * g) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  rw [fourier_apply,fourier_apply,star_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,star_smul,complex_star_basis,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,complexTrace_mul_basis,EmbeddingLike.apply_eq_iff_eq,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Pi.mul_apply,Pi.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem weightedIntegral_positive (hu : B.IsUnital) : IsPositiveTrace B.weightedIntegral := by
  let := B.integralStar
  let := complexStarModule (A := A)
  refine ⟨fun x y => congrArg _ (mul_comm x y),?_,?_⟩
  · intro f
    simp [weightedIntegral,star_sum,star_mul,mul_comm]
  · intro f nz
    rw [mul_comm,← B.fourier_plancherel hu]
    exact B.complexTrace_positive.2.2 (star (B.fourier hu f)) (by simpa using nz) |>
      fun ⟨a,p,h⟩ => ⟨a,p,by simpa only [star_star] using h⟩

/-- The Jones projection is the point mass of the tensor unit. -/
theorem fourier_symm_one (e : I) (he : B.basis e = 1) (i : I) :
    (B.fourier hu).symm 1 i = if i = e then 1 else 0 := by
  have one : b e = 1 := by rw [Module.Basis.baseChange_apply,he,Algebra.TensorProduct.one_def]
  have dim : d e = 1 := by
    change B.fpDim (B.basis e) = 1
    rw [he]
    exact (B.fpDimRingHom hu (B.isTransitive_of_unital hu)).map_one
  rw [fourier_symm_apply,← one,(b).repr_self,Finsupp.single_apply]
  by_cases eq : i = e
  · subst i; simp [dim]
  · simp [eq,Ne.symm eq]

/-- The canonically normalized fusion bialgebra of any fusion ring. -/
def fusionBialgebra (hu : B.IsUnital) :
    let := B.integralStar
    let := complexStarModule (A := A)
    FusionBialgebra I V := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let e := hu.choose
  have he : B.basis e = 1 := hu.choose_spec
  refine {
    fourier := B.fourier hu
    integral := B.weightedIntegral
    trace := B.complexTrace
    integral_positive := B.weightedIntegral_positive hu
    trace_positive := B.complexTrace_positive
    plancherel := B.fourier_plancherel hu
    schur := B.fourier_schur hu
    dual := B.dual
    dual_involutive := B.dual_involutive
    conjugation := ?_
    unit := e
    jones := B.fourier_symm_one hu e he
    normalized := ?_ }
  · intro f i
    rw [B.fourier_star hu,LinearEquiv.symm_apply_apply]
  · have dim : B.fpDim 1 = 1 := (B.fpDimRingHom hu (B.isTransitive_of_unital hu)).map_one
    simp [weightedIntegral,B.fourier_symm_one hu e he,he,dim]

end CatLib.BasedRingData
