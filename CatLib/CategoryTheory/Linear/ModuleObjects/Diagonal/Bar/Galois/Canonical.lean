/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:27:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Regular


/-! # The regular Galois map and one-sided multiplication
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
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

/-- The canonical map of a left module coalgebra on H. -/
def canonical (d : H →ₗ[k] T₂) : T₂ →ₗ[k] T₂ :=
  (LinearMap.mul' k (T₂)).comp (TensorProduct.map
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)).toLinearMap d)

theorem canonical_tmul (d : H →ₗ[k] T₂) (a b : H) :
    canonical d (a ⊗ₜ[k] b) = (a ⊗ₜ[k] 1) * d b := rfl

theorem canonical_left (d : H →ₗ[k] T₂) (a : H) (t : T₂) :
    canonical d ((a ⊗ₜ[k] 1) * t) = (a ⊗ₜ[k] 1) * canonical d t := by
  induction t using TensorProduct.inductionOn with
  | tmul b c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, canonical_tmul, canonical_tmul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]

/-- The regular Galois map of the original bialgebra. -/
def standard (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    H ⊗[k] H →ₗ[k] H ⊗[k] H := canonical (comul (R := k))

theorem canonical_right (z t : T₂) : canonical (right z) t = standard k H t * z := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [canonical_tmul, right_apply, ← mul_assoc]
    rfl
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy]

theorem canonical_eq {d : H →ₗ[k] T₂} (h : Equivariant d) (t : T₂) :
    canonical d t = standard k H t * d 1 := by
  conv => lhs; rw [eq_right h]
  exact canonical_right _ _

/-- For an arbitrary bialgebra a unit twist preserves and reflects the
Galois condition. -/
theorem twist_bijective (x : (T₂)ˣ) :
    Function.Bijective (canonical (right x.inv)) ↔ Function.Bijective (standard k H) := by
  have e : ⇑(canonical (right x.inv)) = (· * x.inv) ∘ standard k H :=
    funext (canonical_right _)
  rw [e]
  exact Function.Bijective.of_comp_iff'
    (IsUnit.isUnit_iff_mulRight_bijective.mp x⁻¹.isUnit) _

theorem bijective_iff {d : H →ₗ[k] T₂} (e : Equivariant d)
    (b : Function.Bijective (standard k H)) :
    Function.Bijective (canonical d) ↔ IsUnit (d 1) := by
  have p : ⇑(canonical d) = (· * d 1) ∘ standard k H := funext (canonical_eq e)
  rw [p, IsUnit.isUnit_iff_mulRight_bijective]
  exact Function.Bijective.of_comp_iff _ b

end CatLib.ModuleObjects.Diagonal.Bar.Galois
