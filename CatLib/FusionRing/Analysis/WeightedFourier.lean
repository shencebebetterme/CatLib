/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:43:54 +08:00
-/
module

public import CatLib.FusionRing.Analysis.AtomBasis

/-! # Constructing a fusion bialgebra from a nonnegative real basis

For the converse in Theorem 2.17 of Liu, Palcoux and Wu we allow any
positive weights constant on dual pairs and normalized at the unit.
In particular we can take the Frobenius–Perron dimensions of the basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis
open scoped ComplexOrder Classical
open FusionBialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] (B : FusionAlgebraBasis I A)
local notation "b" => B.basis

/-- Square roots of the masses, indexed by the atoms. -/
structure Weights where
  value : I → ℝ
  pos : ∀ i, 0 < value i
  dual : ∀ i, value (B.dual i) = value i
  unit : value B.unit = 1

variable {B} (w : B.Weights)
namespace Weights
local notation "d" => (fun i => (w.value i : ℂ))

omit [Fintype I] in
theorem ne (i : I) : d i ≠ 0 := Complex.ofReal_ne_zero.mpr (w.pos i).ne'

omit [Fintype I] in
theorem nonneg (i : I) : 0 ≤ d i := Complex.zero_le_real.mpr (w.pos i).le

def rescale : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) where
  toFun f i := d i * f i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
  invFun f i := f i / d i
  left_inv _ := funext fun i => mul_div_cancel_left₀ _ (w.ne i)
  right_inv _ := funext fun i => mul_div_cancel₀ _ (w.ne i)

def fourier : (I → ℂ) ≃ₗ[ℂ] A := w.rescale.trans (b).equivFun.symm

theorem fourier_eq (f : I → ℂ) : w.fourier f = ∑ i, (d i * f i) • b i :=
  (b).equivFun_symm_apply _

theorem inverse_eq (x : A) (i : I) : w.fourier.symm x i = (b).repr x i / d i := rfl

theorem point_image (i : I) : w.fourier (point i) = d i • b i := by
  rw [w.fourier_eq,Finset.sum_eq_single i]
  · rw [point_self,mul_one]
  · intro j _ h; simp [point_apply,h]
  · simp

def integral : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ i, d i ^ 2 * f i
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum,mul_left_comm]

theorem point_integral (i : I) : w.integral (point i) = d i ^ 2 := by
  change (∑ j, d j ^ 2 * point i j) = _
  simp [point_apply]

theorem schur (f g : I → ℂ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ w.fourier.symm (w.fourier f * w.fourier g) := by
  intro k
  rw [w.inverse_eq,div_eq_mul_inv,← Complex.ofReal_inv]
  refine _root_.mul_nonneg ?_ (Complex.zero_le_real.mpr (inv_nonneg.mpr (w.pos k).le))
  rw [w.fourier_eq,w.fourier_eq]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  exact _root_.mul_nonneg (_root_.mul_nonneg (w.nonneg j) (hg j))
    (_root_.mul_nonneg (_root_.mul_nonneg (w.nonneg i) (hf i)) (B.nonneg i j k))

theorem inverse_unit : w.fourier.symm 1 = point B.unit := by
  apply w.fourier.injective
  simp only [LinearEquiv.apply_symm_apply,w.point_image,B.basis_unit,w.unit,Complex.ofReal_one,one_smul]

variable [StarModule ℂ A]

theorem star_fourier (f : I → ℂ) :
    star (w.fourier f) = w.fourier (fun i => star (f (B.dual i))) := by
  rw [w.fourier_eq,w.fourier_eq,star_sum,← Equiv.sum_comp B.dual (fun i =>
    (d i * star (f (B.dual i))) • b i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_smul,B.star_basis,B.dual_dual,w.dual,star_mul',Complex.star_def,Complex.conj_ofReal]

theorem plancherel (f g : I → ℂ) :
    B.trace (star (w.fourier f) * w.fourier g) = w.integral (star f * g) := by
  change _ = ∑ i, d i ^ 2 * (star (f i) * g i)
  rw [w.fourier_eq,w.fourier_eq]
  simp only [star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,Finset.smul_sum,B.orthogonal,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,star_mul',Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem positive : IsPositiveTrace w.integral := by
  refine ⟨fun x y => congrArg _ (mul_comm x y),?_,?_⟩
  · intro f
    simp [integral,star_sum,star_mul,mul_comm]
  · intro f hf
    obtain ⟨r,p,t⟩ := B.trace_positive.2.2 (star (w.fourier f)) (by simpa using hf)
    rw [star_star,w.plancherel,mul_comm] at t
    exact ⟨r,p,t⟩

def bialgebra : FusionBialgebra I A where
  fourier := w.fourier
  integral := w.integral
  trace := B.trace
  integral_positive := w.positive
  trace_positive := B.trace_positive
  plancherel := w.plancherel
  schur := w.schur
  dual := B.dual
  dual_involutive := B.dual_dual
  conjugation f i := by rw [w.star_fourier,LinearEquiv.symm_apply_apply]
  unit := B.unit
  jones i := by rw [w.inverse_unit,point_apply]
  normalized := by simp only [w.inverse_unit,w.point_integral,w.unit,Complex.ofReal_one,one_pow]

theorem bialgebra_weight (i : I) : w.bialgebra.weight i = w.value i := by
  change Real.sqrt (w.integral (point i)).re = _
  rw [w.point_integral,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (w.pos i).le]

theorem bialgebra_atom (i : I) : w.bialgebra.atom i = b i := by
  rw [atom,w.bialgebra_weight]
  change (d i)⁻¹ • w.fourier _ = _
  rw [w.point_image,inv_smul_smul₀ (w.ne i)]

end Weights
end CatLib.FusionAlgebraBasis
