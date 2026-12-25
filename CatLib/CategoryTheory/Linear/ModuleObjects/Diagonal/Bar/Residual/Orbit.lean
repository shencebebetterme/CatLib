/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:54:46 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Action
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Coalgebra
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Letters
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas


/-! # A free orbit of primitives and its alternating tensors
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "B" => algebra k H
open CatLib.Cosimplicial.Tangent
local notation "hB" => commutative k H
local notation "hU" => one_commutative U k
local notation "P" => skewPrimitive k (1 : H) 1

variable (k)
local notation "A" => Free k

def mover : groupLikes k (A) := ⟨g k, groupLike_g k⟩

/-- The orbit of the primitive generator under the positive powers of the unit. -/
def orbit : ℕ → skewPrimitive k (1 : A) 1
  | 0 => ⟨x k, primitive_x k⟩
  | n + 1 => conjugatePrimitive (mover k) (orbit n)

theorem orbit_val (n : ℕ) : (orbit k n).val = word k (letters n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (g k).val * (orbit k n).val * (g k).inv = _
    rw [ih, letters, map_mul, map_mul]
    rfl

def detect (i : ℕ) : (A ⊗[k] A) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (coefficient k i) (coefficient k (i+1)))

theorem detect_pair (i j l : ℕ) :
    detect k i ((orbit k j).val ⊗ₜ[k] (orbit k l).val) =
      (if j = i then 1 else 0) * (if l = i+1 then 1 else 0) := by
  rw [orbit_val, orbit_val, detect, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, coefficient_word, coefficient_word]

theorem detect_alternation (i j : ℕ) :
    detect k i ((orbit k j).val ⊗ₜ[k] (orbit k (j+1)).val -
      (orbit k (j+1)).val ⊗ₜ[k] (orbit k j).val) = if j = i then 1 else 0 := by
  rw [map_sub, detect_pair, detect_pair]
  split_ifs <;> first | omega | simp

end CatLib.ModuleObjects.Diagonal.Bar.Residual
