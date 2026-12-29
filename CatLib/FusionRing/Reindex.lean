/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:48:37 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis

/-! # Changing the labels of a based ring

A bijection of labels preserves the positive integral lattice and the
unit-support trace. The based duality is conjugated by the bijection.
-/

@[expose] public section
noncomputable section
namespace CatLib
variable {I J R : Type*} [Ring R]

namespace PositiveBasis
variable (B : PositiveBasis I R) (e : J ≃ I)

/-- Use the same integral basis with labels pulled back along `e`. -/
def reindex : PositiveBasis J R where
  basis := B.basis.reindex e.symm
  mul_nonneg i j k := by
    simp only [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact B.mul_nonneg _ _ _
  one_nonneg i := by
    rw [Module.Basis.repr_reindex_apply]
    exact B.one_nonneg _

theorem reindex_tau : (B.reindex e).tau = B.tau := by
  classical
  apply (B.reindex e).basis.ext
  intro i
  rw [tau_basis]
  simp only [reindex, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, tau_basis]

end PositiveBasis

namespace BasedRingData
variable (B : BasedRingData I R) (e : J ≃ I)

/-- Pull the labels of a based ring back along a bijection. -/
def reindex : BasedRingData J R where
  toPositiveBasis := B.toPositiveBasis.reindex e
  dual := e.trans (B.dual.trans e.symm)
  dual_involutive i := by simp [B.dual_involutive (e i)]
  anti := B.anti
  anti_basis i := by
    simp [PositiveBasis.reindex, Module.Basis.reindex_apply, B.anti_basis]
  tau_mul i j := by
    classical
    rw [PositiveBasis.reindex_tau]
    simp only [PositiveBasis.reindex, Module.Basis.reindex_apply, Equiv.symm_symm,
      B.tau_mul, Equiv.trans_apply, Equiv.eq_symm_apply]

@[simp] theorem reindex_basis (i : J) : (B.reindex e).basis i = B.basis (e i) :=
  B.basis.reindex_apply e.symm i

@[simp] theorem reindex_dual (i : J) : (B.reindex e).dual i = e.symm (B.dual (e i)) := rfl

@[simp] theorem reindex_coeff (i j k : J) :
    (B.reindex e).coeff i j k = B.coeff (e i) (e j) (e k) := by
  simp only [PositiveBasis.coeff, reindex, PositiveBasis.reindex, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm]

end BasedRingData
end CatLib
