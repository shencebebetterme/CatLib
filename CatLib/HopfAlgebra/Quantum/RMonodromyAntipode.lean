/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:31:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldFourth
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.Quantum.RAntipode

/-! # Flipping the tensor legs and applying the antipode

This algebra antihomomorphism carries Δx to Δ(Sx) and fixes the double
crossing. It is useful to keep track of the reversed product explicitly.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra TensorLeg TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "T₂" => H ⊗[k] H

/-- The anti-coalgebra formula for the antipode uses this two-leg map. -/
def flipAntipodes : T₂ →ₗ[k] T₂ :=
  (TensorProduct.map (S) (S)).comp (TensorProduct.comm k H H).toLinearMap

theorem flipAntipodes_mul (x y : T₂) :
    flipAntipodes (x * y) = flipAntipodes y * flipAntipodes x := by
  induction x with
  | add a b ha hb => simp only [add_mul, map_add, mul_add, ha, hb]
  | tmul a b =>
    induction y with
    | add c d hc hd => simp only [mul_add, map_add, add_mul, hc, hd]
    | tmul c d => simp [flipAntipodes, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

@[simp] theorem flipAntipodes_one : flipAntipodes (1 : T₂) = 1 := by
  simp [flipAntipodes, Algebra.TensorProduct.one_def]

theorem flipAntipodes_inverse (p : T₂ˣ) (v : T₂ˣ) (h : flipAntipodes p.val = v.val) :
    flipAntipodes (p⁻¹).val = (v⁻¹).val := by
  have e := congrArg flipAntipodes p.val_inv
  rw [flipAntipodes_mul, h, flipAntipodes_one] at e
  calc _ = (flipAntipodes p.inv * v.val) * v.inv := by simp [mul_assoc]
       _ = _ := by rw [e, one_mul]; rfl

variable (q : QuasitriangularStructure k H)

theorem antipodes_R : TensorProduct.map (S) (S) q.R.val = q.R.val := by
  have both (z : H ⊗[k] H) : (S).lTensor H ((S).rTensor H z) = TensorProduct.map (S) (S) z := by
    induction z with
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have cancel (z : H ⊗[k] H) : (S).lTensor H (q.antipode_bijective.inverse.toLinearMap.lTensor H z) = z := by
    induction z with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← both, q.antipode_first_R, ← q.inverse_last_R, cancel]

private theorem flipAntipodes_eq (z : H ⊗[k] H) :
    flipAntipodes z = (σ) (TensorProduct.map (S) (S) z) := by
  induction z with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem flipAntipodes_monodromy : flipAntipodes (flipUnit q.R * q.R).val =
    (flipUnit q.R * q.R).val := by
  change flipAntipodes ((σ) q.R.val * q.R.val) = (σ) q.R.val * q.R.val
  rw [flipAntipodes_mul, flipAntipodes_eq q.R.val, q.antipodes_R]
  change _ * TensorProduct.map (S) (S) ((σ) ((σ) q.R.val)) = _
  rw [show (σ) ((σ) q.R.val) = q.R.val from (σ).symm_apply_apply _, q.antipodes_R]

end CatLib.QuasitriangularStructure
