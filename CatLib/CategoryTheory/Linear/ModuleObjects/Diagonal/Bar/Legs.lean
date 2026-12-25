/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:15:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Unary


/-! # Ordinary two- and three-tensors over a commutative ground ring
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

variable (k H)

/-- Reassociate on the right and put back the final k. -/
def ternary : T₃ ≃ₐ[k] power k H 3 :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[k] H) (binary k H)

/-- Insert a leading unit. -/
def lastPair : T₂ →ₐ[k] T₃ := Algebra.TensorProduct.includeRight

/-- Insert a trailing unit. -/
def firstPair : T₂ →ₐ[k] T₃ :=
  Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeLeft

/-- Reassociate the first-leg coproduct to the right. -/
def firstDelta (d : H →ₐ[k] T₂) : T₂ →ₐ[k] T₃ :=
  (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
    (Algebra.TensorProduct.map d (AlgHom.id k H))

/-- The second-leg coproduct. -/
def lastDelta (d : H →ₐ[k] T₂) : T₂ →ₐ[k] T₃ :=
  Algebra.TensorProduct.map (AlgHom.id k H) d

/-- The two partial counits. -/
def firstEps : T₂ →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k H))

def lastEps : T₂ →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) ε)

variable {k H}

theorem firstEps_tmul (a b : H) : firstEps k H (a ⊗ₜ[k] b) = ε a • b := rfl
theorem lastEps_tmul (a b : H) : lastEps k H (a ⊗ₜ[k] b) = ε b • a := rfl

theorem ternary_tmul (a b c : H) :
    ternary k H (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      slot k H 0 a * slot k H 1 b * slot k H 2 c := by
  change pair a (binary k H (b ⊗ₜ[k] c)) = _
  rw [pair_factor, binary_tmul, map_mul, mul_assoc]
  rfl

theorem distribute_first (x : T₂) :
    distribute k H (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 2 by decide) x =
      ternary k H (firstPair k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (a ⊗ₜ[k] (b ⊗ₜ[k] 1))
    rw [ternary_tmul, map_one, mul_one, distribute_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem distribute_last (x : T₂) :
    distribute k H (show (1 : Fin 4) ≤ 2 by decide) (show (2 : Fin 4) ≤ 3 by decide) x =
      ternary k H (lastPair k H x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = ternary k H (1 ⊗ₜ[k] (a ⊗ₜ[k] b))
    rw [ternary_tmul, map_one, one_mul, distribute_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem ternary_first (x : T₂) (c : H) :
    ternary k H (TensorProduct.assoc k H H H (x ⊗ₜ[k] c)) =
      distribute k H (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 2 by decide) x *
        slot k H 2 c := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.assoc_tmul, ternary_tmul, distribute_tmul]
    rfl
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hy, add_mul]

theorem ternary_last (a : H) (x : T₂) :
    ternary k H (a ⊗ₜ[k] x) =
      slot k H 0 a *
        distribute k H (show (1 : Fin 4) ≤ 2 by decide) (show (2 : Fin 4) ≤ 3 by decide) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    rw [ternary_tmul, mul_assoc, distribute_tmul]
    rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, mul_add]

end CatLib.ModuleObjects.Diagonal.Bar
