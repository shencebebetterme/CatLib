/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:02:29 +08:00
-/
module

public import CatLib.FusionRing.Analysis.TwoPointFourier
public import CatLib.FusionRing.Analysis.SelfDualMatrix

/-! # A nontrivial symmetrically self-dual Fourier pair

For the two-point group both traces can be made the average of
the two function values. The transform is the normalized Hadamard
matrix and the two star isomorphisms are identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.TwoPoint
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

def standard : (basis false).Weights where
  value _ := 1
  pos _ := one_pos
  dual _ := rfl
  unit := rfl

def factor := Real.sqrt (1/2)

theorem factor_pos : 0 < factor := Real.sqrt_pos.mpr (by norm_num)

theorem factor_sq : (factor : ℂ) ^ 2 = 1/2 := by
  rw [← Complex.ofReal_pow,factor,Real.sq_sqrt (by norm_num)]
  norm_num

def balanced := standard.bialgebra.toFourierPair.rescale factor_pos
  (show (0 : ℝ) < 1/2 by norm_num) one_pos (by rw [mul_one,factor,Real.sq_sqrt (by norm_num)])

theorem average (f : Bool → ℂ) :
    balanced.trace f = (f false + f true) / 2 ∧ balanced.integral f = (f false + f true) / 2 := by
  constructor
  · change ((1 : ℝ) : ℂ) * ((basis false).trace f) = _
    rw [Complex.ofReal_one,one_mul,FusionAlgebraBasis.trace,Module.Basis.coord_apply]
    change ((Module.Basis.ofEquivFun (coefficients false)).repr f) false = _
    rw [Module.Basis.ofEquivFun_repr_apply]
    rfl
  · change (((1/2 : ℝ) : ℂ) * standard.integral f) = _
    simp [standard,FusionAlgebraBasis.Weights.integral]
    ring

theorem hadamard (f : Bool → ℂ) (j : Bool) :
    balanced.fourier f j = (factor : ℂ) * (f false + (if j then -1 else 1) * f true) := by
  change ((factor : ℂ) • standard.fourier f) j = _
  rw [standard.fourier_eq,Fintype.sum_bool]
  cases j <;> simp [standard,basis,entries,add_comm]

theorem involutive (f : Bool → ℂ) : balanced.fourier (balanced.fourier f) = f := by
  ext1 j
  cases j <;> simp [hadamard]
  · linear_combination 2 * f false * factor_sq
  · linear_combination 2 * f true * factor_sq

def selfDual : balanced.SelfDual where
  fromFunctions := StarAlgEquiv.refl _ _
  toFunctions := StarAlgEquiv.refl _ _
  interchange f := by
    change balanced.fourier f = star (balanced.fourier.symm (star f))
    have e : balanced.fourier.symm (star f) = balanced.fourier (star f) :=
      balanced.fourier.injective (by rw [LinearEquiv.apply_symm_apply,involutive])
    rw [e]
    ext1 j
    cases j <;> simp [hadamard,star_mul',mul_comm]
  trace_from f := (average f).1.trans (average f).2.symm
  trace_to f := (average f).2.trans (average f).1.symm

theorem balanced_symmetric : selfDual.Symmetric := fun _ => rfl

theorem balanced_S_symmetric : selfDual.S.IsSymm :=
  selfDual.symmetric_iff_matrix.mp balanced_symmetric

end CatLib.FusionBialgebra.TwoPoint
