/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.Algebra.Group.Units.Opposite

/-! # Invariance of Frobenius–Perron dimension under based anti-automorphisms -/

@[expose] public section
noncomputable section
open scoped Classical TensorProduct
namespace CatLib.PositiveBasis

/-- The regular representation detects invertibility, so its matrix has the spectrum
of the algebra element itself. -/
theorem spectrum_leftMulMatrix {ι K V : Type*} [Field K] [Ring V] [Algebra K V] [Fintype ι]
    (b : Module.Basis ι K V) (a : V) : spectrum K (Algebra.leftMulMatrix b a) = spectrum K a := by
  rw [Algebra.leftMulMatrix_apply, LinearMap.spectrum_toMatrix]
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul K V).commutes r, ← map_sub,
    Module.End.isUnit_iff, IsUnit.isUnit_iff_mulLeft_bijective]
  rfl

variable {ι A : Type*} [Ring A] [Fintype ι] (B : PositiveBasis ι A)

/-- For an integral element, the complex regular matrix is obtained by extending scalars. -/
private theorem map_leftMulMatrix (x : A) :
    (Algebra.leftMulMatrix B.basis x).map (Int.castRingHom ℂ) =
    Algebra.leftMulMatrix (B.basis.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℤ] x) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Extending a ring anti-isomorphism over the complex scalars gives an
anti-isomorphism of complexifications. -/
private def complexAnti (f : A ≃+* Aᵐᵒᵖ) : (ℂ ⊗[ℤ] A) ≃ₐ[ℂ] (ℂ ⊗[ℤ] A)ᵐᵒᵖ :=
  let cop : ℂ ≃ₐ[ℂ] ℂᵐᵒᵖ := AlgEquiv.ofLinearEquiv (MulOpposite.opLinearEquiv ℂ) rfl
    fun x y => MulOpposite.unop_injective (mul_comm x y)
  (Algebra.TensorProduct.congr cop f.toIntAlgEquiv).trans (Algebra.TensorProduct.opAlgEquiv ℤ ℂ ℂ A)

private theorem spectrum_op {K V : Type*} [Field K] [Ring V] [Algebra K V] (a : V) :
    spectrum K (MulOpposite.op a) = spectrum K a := by
  ext r
  simpa only [spectrum.mem_iff, MulOpposite.algebraMap_apply, ← MulOpposite.op_sub] using
    not_congr (isUnit_op (m := algebraMap K V r - a))

/-- EGNO 3.3.9. Every permutation of the distinguished basis extending to an
anti-automorphism preserves Frobenius–Perron dimension. -/
theorem fpDim_anti (f : A ≃+* Aᵐᵒᵖ) (p : Equiv.Perm ι)
    (hf : ∀ i, (f (B.basis i)).unop = B.basis (p i)) (x : A) :
    B.fpDim (f x).unop = B.fpDim x := by
  let L : A →ₗ[ℤ] A :=
    (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp f.toAddMonoidHom).toIntLinearMap
  have eq : B.fpDim.comp L = B.fpDim := by
    apply B.basis.ext
    intro i
    change B.fpDim (f (B.basis i)).unop = _
    rw [hf]
    simp only [fpDim, Module.Basis.constr_basis, B.map_leftMulMatrix, spectralRadius_eq_of_unital,
      spectrum_leftMulMatrix]
    have trans := AlgEquiv.spectrum_eq (complexAnti f) ((1 : ℂ) ⊗ₜ[ℤ] B.basis i)
    change spectrum ℂ (MulOpposite.op ((1 : ℂ) ⊗ₜ[ℤ] (f (B.basis i)).unop)) = _ at trans
    rw [spectrum_op, hf] at trans
    rw [trans]
  exact DFunLike.congr_fun eq x

end CatLib.PositiveBasis
