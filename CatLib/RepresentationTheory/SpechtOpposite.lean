/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:38 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtProjector
public import Mathlib.Algebra.Module.Equiv.Opposite

/-! # Reversing the two symmetrizations

Inverting the group elements exchanges the two orders of applying the
row and column sums. In particular the same scalar normalizes both.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv MulOpposite
open scoped MonoidAlgebra Classical
variable (k : Type*) [Field k] {G : Type*} [Group G]

def reverseHom : k[G] →ₐ[k] k[G]ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ G {
    toFun := fun g => op (MonoidAlgebra.of k G g⁻¹)
    map_one' := by rw [inv_one,map_one]; rfl
    map_mul' := by intros; rw [mul_inv_rev,map_mul]; rfl }

def reverse : k[G] →ₗ[k] k[G] :=
  (opLinearEquiv k).symm.toLinearMap.comp (reverseHom k).toLinearMap

@[simp] theorem reverse_of (g : G) :
    reverse k (MonoidAlgebra.of k _ g) = MonoidAlgebra.of k _ g⁻¹ := by
  change (reverseHom k (MonoidAlgebra.of k _ g)).unop = _
  rw [reverseHom,MonoidAlgebra.lift_of]
  rfl

@[simp] theorem reverse_mul (a b : k[G]) : reverse k (a*b) = reverse k b * reverse k a := by
  change (reverseHom k (a*b)).unop = _
  rw [map_mul]
  rfl

variable {n : ℕ} {p : Nat.Partition n} (T : Tableau p)

@[simp] theorem reverse_rowSum : reverse k (T.rowSum k) = T.rowSum k := by
  rw [Tableau.rowSum,map_sum]
  apply Fintype.sum_equiv (Equiv.inv T.rows)
  intro a
  exact reverse_of k _

@[simp] theorem reverse_columnSum : reverse k (T.columnSum k) = T.columnSum k := by
  rw [Tableau.columnSum,map_sum]
  apply Fintype.sum_equiv (Equiv.inv T.columns)
  intro a
  rw [map_smul,reverse_of]
  change _ = sign k a.val⁻¹ • MonoidAlgebra.of k _ a.val⁻¹
  rw [sign,sign,Perm.sign_inv]

variable [CharZero k]

theorem normalize_reverse :
    (T.normalize k).choose • (T.rowSum k * T.columnSum k * (T.rowSum k * T.columnSum k)) =
      T.rowSum k * T.columnSum k := by
  simpa only [Tableau.young,map_smul,reverse_mul,reverse_rowSum,reverse_columnSum] using
    congrArg (reverse k) (T.normalize k).choose_spec

theorem normalize_ne_zero : (T.normalize k).choose ≠ 0 := by
  intro h
  have eq := (T.normalize k).choose_spec
  rw [h,zero_smul] at eq
  exact T.young_ne_zero k eq.symm

end CatLib.Specht
