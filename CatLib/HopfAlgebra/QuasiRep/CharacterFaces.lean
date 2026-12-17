/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:37:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Classification
public import CatLib.HopfAlgebra.Quantum.QuasiHopf
public import CatLib.GroupTheory.AssociatorCocycle

/-! # The pentagon on the character group of a commutative Hopf algebra

The five maps in the pentagon are the five faces of the bar construction
after evaluating on characters. In characteristic zero these evaluations
also detect equality for finite-dimensional algebras over a closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra.Character
open TensorProduct FiniteFunctions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

local notation "D" => WithConv (H →ₐ[k] k)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))
local notation "Δ" => Coalgebra.comul (R := k) (A := H)
local notation "ε" => Coalgebra.counit (R := k) (A := H)

def eval₂ (a b : D) : T₂ →ₐ[k] k :=
  Algebra.TensorProduct.lift a.ofConv b.ofConv fun _ _ => Commute.all _ _

def eval₃ (a b c : D) : T₃ →ₐ[k] k :=
  Algebra.TensorProduct.lift a.ofConv (eval₂ b c) fun _ _ => Commute.all _ _

def eval₄ (a b c d : D) : T₄ →ₐ[k] k :=
  Algebra.TensorProduct.lift a.ofConv (eval₃ b c d) fun _ _ => Commute.all _ _

@[simp] theorem two (a b : D) (x y : H) :
    eval₂ a b (x ⊗ₜ[k] y) = a x * b y := rfl

@[simp] theorem three (a b c : D) (x : H) (y : T₂) :
    eval₃ a b c (x ⊗ₜ[k] y) = a x * eval₂ b c y := rfl

@[simp] theorem four (a b c d : D) (x : H) (y : T₃) :
    eval₄ a b c d (x ⊗ₜ[k] y) = a x * eval₃ b c d y := rfl

theorem eval_comul (a b : D) (x : H) : eval₂ a b ((Δ) x) = (a * b) x := by
  rw [FiniteFunctions.mul_apply]
  generalize (Δ) x = t
  induction t with
  | tmul _ _ => rfl
  | add _ _ h j => simp only [map_add, h, j]

theorem first (a b c d : D) (t : T₃) :
    eval₄ a b c d (deltaFirst (Δ) t) = eval₃ (a*b) c d t := by
  unfold deltaFirst
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, three, ← eval_comul]
    generalize (Δ) x = r
    induction r with
    | tmul _ _ => simp [mul_assoc]
    | add _ _ h j => simp only [add_tmul, map_add, h, j, add_mul]

theorem middle (a b c d : D) (t : T₃) :
    eval₄ a b c d (deltaMiddle (Δ) t) = eval₃ a (b*c) d t := by
  unfold deltaMiddle
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, map_add, h, j]
    | tmul y z =>
      rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        three, two, ← eval_comul]
      generalize (Δ) y = r
      induction r with
      | tmul _ _ => simp [mul_assoc]
      | add _ _ h j => simp only [add_tmul, map_add, tmul_add, h, j, add_mul, mul_add]

theorem last (a b c d : D) (t : T₃) :
    eval₄ a b c d (((Δ).lTensor H |>.lTensor H) t) = eval₃ a b (c*d) t := by
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, map_add, h, j]
    | tmul _ _ => simp [eval_comul]

theorem append (a b c d : D) (t : T₃) :
    eval₄ a b c d (appendOne t) = eval₃ a b c t := by
  unfold appendOne
  induction t with
  | add _ _ h j => simp only [add_tmul, map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, add_tmul, map_add, h, j]
    | tmul _ _ => simp

theorem counit (a b : D) (t : T₃) :
    eval₂ a b ((((TensorProduct.lid k H).toLinearMap.comp ((ε).rTensor H)).lTensor H) t) =
      eval₃ a 1 b t := by
  induction t with
  | add _ _ h j => simp only [map_add, h, j]
  | tmul x y =>
    induction y with
    | add _ _ h j => simp only [tmul_add, map_add, h, j]
    | tmul y z =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, lid_tmul, two, three]
      rw [map_smul]
      rfl

end CatLib.QuasiBialgebra.Character
