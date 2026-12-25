/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:16:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Legs


/-! # The four cofaces and two partial counits on ordinary two-tensors
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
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

theorem binary_zero (x : T₂) :
    (algebra k H).δ 0 (binary k H x) = ternary k H (lastPair k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (1 ⊗ₜ[k] (a ⊗ₜ[k] b))
    rw [binary_tmul, map_mul, face_before (n := 2) 0 0 (by decide),
      face_before (n := 2) 0 1 (by decide), ternary_tmul, map_one, one_mul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem binary_one (x : T₂) :
    (algebra k H).δ 1 (binary k H x) = ternary k H (firstDelta k H Δ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (TensorProduct.assoc k H H H ((Δ a) ⊗ₜ[k] b))
    rw [binary_tmul, map_mul, face_before (n := 2) 1 1 (by decide), ternary_first]
    exact congrArg (· * slot k H 2 b) (face_at (k := k) (0 : Fin 2) a)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem binary_two (x : T₂) :
    (algebra k H).δ 2 (binary k H x) = ternary k H (lastDelta k H Δ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (a ⊗ₜ[k] (Δ b))
    rw [binary_tmul, map_mul, face_after (n := 2) 2 0 (by decide), ternary_last]
    exact congrArg (slot k H 0 a * ·) (face_at (k := k) (1 : Fin 2) b)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem binary_three (x : T₂) :
    (algebra k H).δ 3 (binary k H x) = ternary k H (firstPair k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (a ⊗ₜ[k] (b ⊗ₜ[k] 1))
    rw [binary_tmul, map_mul, face_after (n := 2) 3 0 (by decide),
      face_after (n := 2) 3 1 (by decide), ternary_tmul, map_one, mul_one]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem binary_firstEps (x : T₂) :
    (algebra k H).σ 0 (binary k H x) = unary k H (firstEps k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [binary_tmul, map_mul, degeneracy_at (n := 1), firstEps_tmul, map_smul, unary_eq]
    have e : (algebra k H).σ 0 (slot k H (1 : Fin 2) b) = slot k H 0 b :=
      degeneracy_before (n := 1) 0 0 (by decide) b
    rw [e]
    exact (Algebra.smul_def _ _).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem binary_lastEps (x : T₂) :
    (algebra k H).σ 1 (binary k H x) = unary k H (lastEps k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [binary_tmul, map_mul, degeneracy_at (n := 1), lastEps_tmul, map_smul, unary_eq]
    have e : (algebra k H).σ 1 (slot k H (0 : Fin 2) a) = slot k H 0 a :=
      degeneracy_after (n := 1) 1 0 (by decide) a
    rw [e]
    exact (Algebra.commutes _ _).symm.trans (Algebra.smul_def _ _).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end CatLib.ModuleObjects.Diagonal.Bar
