/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:50:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The inverse convention for a ribbon element

With EGNO Definition 8.11.1 the balancing transformation acts by the
inverse of the ribbon element, as in the correction to Proposition 8.11.2.
-/

@[expose] public section
namespace CatLib.QuasitriangularStructure
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

private def diagonalUnit (u : Hˣ) : (H ⊗[k] H)ˣ where
  val := u.val ⊗ₜ[k] u.val
  inv := u.inv ⊗ₜ[k] u.inv
  val_inv := by rw [Algebra.TensorProduct.tmul_mul_tmul, u.val_inv, Algebra.TensorProduct.one_def]
  inv_val := by rw [Algebra.TensorProduct.tmul_mul_tmul, u.inv_val, Algebra.TensorProduct.one_def]

private theorem comul_inv (u : Hˣ) (central : ∀ h : H, Commute u.val h) (p : (H ⊗[k] H)ˣ)
    (coprod : comul (R := k) u.val = (u.val ⊗ₜ[k] u.val) * p.val) :
    comul (R := k) u.inv = (u.inv ⊗ₜ[k] u.inv) * p.inv := by
  have c (z : H ⊗[k] H) : Commute (u.val ⊗ₜ[k] u.val) z := by
    induction z with
    | add a b ha hb => exact ha.add_right hb
    | tmul a b =>
      unfold Commute SemiconjBy
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        (central a).eq, (central b).eq]
  have commute : Commute (diagonalUnit (k := k) u) p := Units.ext (c p.val).eq
  have eq : Units.map (Bialgebra.comulAlgHom k H).toMonoidHom u = diagonalUnit u * p := Units.ext coprod
  have inv := congrArg Inv.inv eq
  rw [mul_inv_rev, ← commute.inv_left.inv_right.eq] at inv
  exact congrArg Units.val inv

/-- The balancing law for the action of the inverse ribbon element. -/
theorem ribbon_comul_iff (q : QuasitriangularStructure k H) (v : Hˣ) (central : ∀ h, Commute v.val h) :
    comul (R := k) v.val = (v.val ⊗ₜ[k] v.val) * ((q.flipped * q.R)⁻¹).val ↔
      comul (R := k) v.inv = (v.inv ⊗ₜ[k] v.inv) * (q.flipped * q.R).val := by
  constructor
  · exact comul_inv v central (q.flipped * q.R)⁻¹
  · exact comul_inv v⁻¹ (fun h => (central h).units_inv_left) (q.flipped * q.R)

/-- Fixing a unit by the antipode is equivalent to fixing its inverse. -/
theorem antipode_inv_of_fixed (u : Hˣ) (h : antipode k u.val = u.val) :
    antipode k u.inv = u.inv := by
  have e := congrArg (antipode k) u.val_inv
  rw [antipode_mul_antidistrib, h, antipode_one] at e
  calc antipode k u.inv = (antipode k u.inv * u.val) * u.inv := by simp [mul_assoc]
       _ = u.inv := by rw [e, one_mul]

end CatLib.QuasitriangularStructure
