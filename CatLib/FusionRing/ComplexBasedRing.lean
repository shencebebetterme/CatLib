/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveTrace
public import CatLib.FusionRing.BasedRingTrace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The positive trace on the complexification of a multifusion ring -/

@[expose] public section
noncomputable section
open TensorProduct
open scoped TensorProduct ComplexConjugate
namespace CatLib.BasedRingData
variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

/-- The integral star operation is the anti-isomorphism specified by the based ring. -/
@[instance_reducible] def integralStar : StarRing A := by
  let f : A →ₗ[ℤ] A :=
    ((MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ).symm.toAddMonoidHom.comp B.anti.toAddMonoidHom).toIntLinearMap
  have on_basis (i : ι) : f (B.basis i) = B.basis (B.dual i) := B.anti_basis i
  have inv : f.comp f = LinearMap.id := B.basis.ext (fun i => by
    change f (f (B.basis i)) = B.basis i
    rw [on_basis, on_basis, B.dual_involutive])
  exact { star := f, star_add := f.map_add, star_mul := fun x y => congrArg MulOpposite.unop (B.anti.map_mul x y),
          star_involutive := fun x => DFunLike.congr_fun inv x }

/-- Extension of the unit-support functional to the complexified ring. -/
def complexTrace : ℂ ⊗[ℤ] A →ₗ[ℂ] ℂ :=
  (AlgebraTensorModule.rid ℤ ℂ ℂ).toLinearMap.comp (B.tau.baseChange ℂ)

/-- On simple tensors, the complex trace multiplies the integral trace by the scalar. -/
theorem complexTrace_tmul (z : ℂ) (a : A) : B.complexTrace (z ⊗ₜ[ℤ] a) = (B.tau a : ℂ) * z := by
  simp [complexTrace, LinearMap.baseChange_tmul, zsmul_eq_mul]

/-- The trace has the Kronecker pairing on the complexified basis. -/
theorem complexTrace_mul_basis [DecidableEq ι] (i j : ι) :
    B.complexTrace ((B.basis.baseChange ℂ) i * (B.basis.baseChange ℂ) j) =
      if i = B.dual j then (1 : ℂ) else 0 := by
  classical
  simp only [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    B.complexTrace_tmul, B.tau_mul, mul_one]
  split <;> simp

section
variable [StarRing A]

/-- The star operation on a simple tensor conjugates its complex coefficient. -/
theorem complexStarModule : StarModule ℂ (ℂ ⊗[ℤ] A) where
  star_smul z a := by
    induction a using TensorProduct.inductionOn with
    | tmul w y => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add a b ha hb => simp [smul_add, ha, hb]

private theorem star_basis (hB : ∀ j, star (B.basis j) = B.basis (B.dual j)) (i : ι) :
    star ((B.basis.baseChange ℂ) i) = (B.basis.baseChange ℂ) (B.dual i) := by
  simp only [Module.Basis.baseChange_apply]
  rw [TensorProduct.star_tmul, star_one]
  exact congrArg (fun b : A => (1 : ℂ) ⊗ₜ[ℤ] b) (hB i)

end

variable [Fintype ι]

omit [Fintype ι] in
private theorem trace_mul_dual_basis (x : ℂ ⊗[ℤ] A) (i : ι) :
    B.complexTrace (x * (B.basis.baseChange ℂ) (B.dual i)) = (B.basis.baseChange ℂ).repr x i := by
  classical
  let b := B.basis.baseChange ℂ
  have h : B.complexTrace.comp (LinearMap.mulRight ℂ (b (B.dual i))) = b.coord i := by
    apply b.ext
    intro j
    change B.complexTrace (b j * b (B.dual i)) = b.repr (b j) i
    rw [B.complexTrace_mul_basis, B.dual_involutive, b.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  exact DFunLike.congr_fun h x

/-- Scalar extension turns the integral trace into a positive complex trace.
On `x * star x` it is the sum of the squared norms of the basis coefficients. -/
theorem complexTrace_positive :
    let := B.integralStar
    let := complexStarModule (A := A)
    IsPositiveTrace B.complexTrace := by
  classical
  let := B.integralStar
  let := complexStarModule (A := A)
  let b := B.basis.baseChange ℂ
  have st (i : ι) : star (b i) = b (B.dual i) := B.star_basis B.anti_basis i
  have ct (i : ι) : B.complexTrace (b i) = (B.tau (B.basis i) : ℂ) := by
    simp [b, B.complexTrace_tmul]
  have cd (i : ι) : B.tau (B.basis (B.dual i)) = B.tau (B.basis i) := by
    have h := B.tau_mul_dual 1 i
    rw [one_mul] at h
    rw [h, B.tau_basis]
    split_ifs with hi
    · exact hi
    · exact B.unit_coeff_eq_one i hi
  constructor
  · intro x y
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have eq : i = B.dual j ↔ j = B.dual i := by
      constructor <;> rintro rfl <;> exact (B.dual_involutive _).symm
    have hb (u v : ι) : B.complexTrace (b u * b v) = (if u = B.dual v then 1 else 0) :=
      B.complexTrace_mul_basis u v
    rw [hb, hb, if_congr eq rfl rfl, smul_comm]
  constructor
  · intro x
    rw [← b.sum_repr x]
    simp only [star_sum, star_smul, st, map_sum, map_smul, ct, cd, star_intCast]
  · intro x hx
    let z (i : ι) := b.repr x i
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! hz
      apply hx
      rw [← b.sum_repr x]
      exact Finset.sum_eq_zero fun i _ => by rw [show b.repr x i = 0 from hz i, zero_smul]
    refine ⟨∑ i, Complex.normSq (z i), Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩, ?_⟩
    have sx : star x = ∑ i, star (z i) • b (B.dual i) := by
      simpa only [star_sum, star_smul, st, z] using congrArg star (b.sum_repr x).symm
    rw [sx]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show B.complexTrace (x * b (B.dual i)) = z i from B.trace_mul_dual_basis x i]
    exact (mul_comm _ _).trans (Complex.mul_conj (z i))

include B in
/-- EGNO 3.7.7. The complexification of every multifusion ring is semisimple. -/
theorem complexification_isSemisimpleRing : IsSemisimpleRing (ℂ ⊗[ℤ] A) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let : FiniteDimensional ℂ (ℂ ⊗[ℤ] A) := Module.Finite.of_basis (B.basis.baseChange ℂ)
  exact IsPositiveTrace.isSemisimpleRing B.complexTrace_positive

end CatLib.BasedRingData
