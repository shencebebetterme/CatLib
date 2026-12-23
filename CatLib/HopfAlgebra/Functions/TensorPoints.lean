/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:34:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Monoid
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Tensor identities on functions on a finite group

Evaluating a tensor on pairs and triples of points is multiplicative.
The two partial coproducts pull back along the group law. These formulas
reduce the universal R-matrix and twist identities to identities of functions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open TensorProduct FiniteDual TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [Group G] [Finite G]
local notation "H" => G → k
local notation "T₂" => (G → k) ⊗[k] (G → k)
local notation "T₃" => (G → k) ⊗[k] ((G → k) ⊗[k] (G → k))
local notation "Δ" => Bialgebra.comulAlgHom k (G → k)

section Points
omit [Group G] [Finite G]

/-- Multiplicative evaluation of a two-tensor. -/
def eval₂ (k : Type*) [Field k] (x y : G) : (G → k) ⊗[k] (G → k) →ₐ[k] k :=
  Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : G => k) x)
    (Pi.evalAlgHom k (fun _ : G => k) y) (fun _ _ => Commute.all _ _)

@[simp] theorem eval₂_tmul (x y : G) (a b : H) :
    eval₂ k x y (a ⊗ₜ[k] b) = a x * b y := rfl

/-- Multiplicative evaluation of a three-tensor. -/
def eval₃ (k : Type*) [Field k] (x y z : G) :
    (G → k) ⊗[k] ((G → k) ⊗[k] (G → k)) →ₐ[k] k :=
  Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : G => k) x)
    (eval₂ k y z) (fun _ _ => Commute.all _ _)

@[simp] theorem eval₃_tmul (x y z : G) (a : H) (t : T₂) :
    eval₃ k x y z (a ⊗ₜ[k] t) = a x * eval₂ k y z t := rfl

theorem eval₂_ext {s t : T₂} (h : ∀ x y, eval₂ k x y s = eval₂ k x y t) : s = t :=
  tensor_ext h

theorem eval₃_ext {s t : T₃} (h : ∀ x y z, eval₃ k x y z s = eval₃ k x y z t) : s = t :=
  tensor₃_ext h

theorem eval₂_flip (x y : G) (t : T₂) :
    eval₂ k x y (Algebra.TensorProduct.comm k H H t) = eval₂ k y x t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b => exact mul_comm (b x) (a y)

theorem eval₃_assoc (x y z : G) (p : T₂) (a : H) :
    eval₃ k x y z (TensorProduct.assoc k H H H (p ⊗ₜ[k] a)) = eval₂ k x y p * a z := by
  induction p using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [add_tmul, map_add, ha, hb, add_mul]
  | tmul b c => rw [assoc_tmul, eval₃_tmul, eval₂_tmul, eval₂_tmul, mul_assoc]

theorem eval₃_firstTwo (x y z : G) (t : T₂) :
    eval₃ k x y z (firstTwo t) = eval₂ k x y t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [firstTwo]

theorem eval₃_lastTwo (x y z : G) (t : T₂) :
    eval₃ k x y z (lastTwo t) = eval₂ k y z t := by
  change (1 : k) * eval₂ k y z t = _
  rw [one_mul]

theorem eval₃_outerTwo (x y z : G) (t : T₂) :
    eval₃ k x y z (outerTwo t) = eval₂ k x z t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

end Points

theorem eval_counit_left (x : G) (t : T₂) :
    TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H t) x = eval₂ k 1 x t := by
  induction t using TensorProduct.inductionOn with
  | tmul a c => rfl
  | add _ _ ha hc => simp only [map_add, Pi.add_apply, ha, hc]

theorem eval_counit_right (x : G) (t : T₂) :
    TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H t) x = eval₂ k x 1 t := by
  induction t using TensorProduct.inductionOn with
  | tmul a c => exact mul_comm (c 1) (a x)
  | add _ _ ha hc => simp only [map_add, Pi.add_apply, ha, hc]

theorem eval₂_comul (x y : G) (a : H) :
    eval₂ k x y ((Δ) a) = a (x*y) := comul_apply _ _ _

theorem eval₃_deltaFirst (x y z : G) (t : T₂) :
    eval₃ k x y z (deltaFirst (Δ) t) = eval₂ k (x*y) z t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    change eval₃ k x y z (TensorProduct.assoc k H H H ((Δ) a ⊗ₜ[k] b)) = _
    rw [eval₃_assoc, eval₂_comul, eval₂_tmul]

theorem eval₃_deltaLast (x y z : G) (t : T₂) :
    eval₃ k x y z (deltaLast (Δ) t) = eval₂ k x (y*z) t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    change eval₃ k x y z (a ⊗ₜ[k] (Δ) b) = _
    rw [eval₃_tmul, eval₂_comul, eval₂_tmul]

end CatLib.FiniteFunctions
