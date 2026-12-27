/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:11:05 +08:00
-/
module

public import CatLib.BraidGroup.Burau.Basic
public import CatLib.BraidGroup.Hecke.Representation

/-! # The Burau actions of the Hecke algebra

The block representation has Hecke parameter `xy`. Reduction at `y = 1`
preserves the quadratic relation, giving the integral reduced action.
-/

@[expose] public section

namespace CatLib.Burau
open Matrix LaurentPolynomial ArtinBraid
variable {R : Type*} [CommRing R] {n : ℕ}

theorem blockMat_quadratic (x y : R) (i : Fin (n - 1)) :
    let M := blockMat (block x y) i
    M * M = (1 - x * y) • M + algebraMap R _ (x * y) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, add_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec,
    smul_mulVec, one_mulVec, blockMat_mulVec, blockMat_mulVec]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : k = lo i
  · subst k
    simp only [blockFun_lo, blockFun_hi, block_apply_zero_zero, block_apply_zero_one,
      block_apply_one_zero, block_apply_one_one]
    ring
  by_cases h' : k = hi i
  · subst k
    simp only [blockFun_lo, blockFun_hi, block_apply_zero_zero, block_apply_zero_one,
      block_apply_one_zero, block_apply_one_one]
    ring
  simp only [blockFun_of_ne _ _ _ h h']
  ring

theorem reducedMat_quadratic (x : R) (i : Fin n) :
    reducedMat x i * reducedMat x i =
      (1 - x) • reducedMat x i + algebraMap R _ x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, add_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec,
    smul_mulVec, one_mulVec]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reducedMat_mulVec,
    Nat.succ_ne_self, ite_true, ite_false, zero_add]
  by_cases h : k = i
  · subst k
    simp
    ring
  rw [ite_eq_right h, ite_eq_right h]
  ring

/-- Two-parameter Burau action on the defining module. -/
def hecke (x y : Rˣ) (n : ℕ) :
    HeckeAlgebra R (1 - x.val * y.val) (x.val * y.val) n →ₐ[R] Matrix (Fin n) (Fin n) R :=
  HeckeAlgebra.liftBraid _ _ ((Units.coeHom _).comp (rep x y n)) fun i => by
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, ← show GroupOn.σ i = generator n i from rfl, rep_σ]
    exact blockMat_quadratic x.val y.val i

/-- The reduced Burau action over the integral Laurent polynomial ring. -/
noncomputable def reducedHecke (n : ℕ) :
    HeckeAlgebra (LaurentPolynomial ℤ) (1 - T 1) (T 1) n →ₐ[LaurentPolynomial ℤ]
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  HeckeAlgebra.liftBraid _ _ ((Units.coeHom _).comp (reducedBurau n)) fun i => by
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, ← show GroupOn.σ i = generator n i from rfl, reducedBurau_σ_val]
    exact reducedMat_quadratic (T 1 : LaurentPolynomial ℤ) i

@[simp] theorem hecke_braid (x y : Rˣ) [Invertible (x.val * y.val)] (β : GroupOn n) :
    hecke x y n (HeckeAlgebra.braid (1 - x.val * y.val) (x.val * y.val) n β) =
      (rep x y n β).val := by
  rw [hecke, HeckeAlgebra.liftBraid_apply]
  rfl

@[simp] theorem reducedHecke_braid [Invertible (T 1 : LaurentPolynomial ℤ)] (β : GroupOn n) :
    reducedHecke n (HeckeAlgebra.braid (1 - T 1) (T 1) n β) =
      (reducedBurau n β).val := by
  rw [reducedHecke, HeckeAlgebra.liftBraid_apply]
  rfl

end CatLib.Burau
