/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:31:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Module


/-! # Independence of the regular module isomorphism in the Galois condition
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
variable {V : Type*} [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]

variable (k) (e : H ≃ₗ[H] V)

/-- Transport on the two output factors. -/
def onBoth : T₂ ≃ₗ[k] V ⊗[k] V :=
  TensorProduct.congr (e.restrictScalars k) (e.restrictScalars k)

def onSecond : T₂ ≃ₗ[k] H ⊗[k] V :=
  TensorProduct.congr (LinearEquiv.refl k H) (e.restrictScalars k)

theorem onBoth_tmul (a b : H) : onBoth k e (a ⊗ₜ[k] b) = e a ⊗ₜ[k] e b := rfl

theorem onBoth_mul (x y : T₂) :
    onBoth k e (x*y) = operation k H V x (onBoth k e y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, onBoth_tmul, onBoth_tmul, operation_tmul]
      exact congrArg₂ (fun u v : V => u ⊗ₜ[k] v) (e.map_smul a p) (e.map_smul b q)
    | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]
  | add a b ha hb => rw [add_mul, map_add, map_add, LinearMap.add_apply, ha, hb]

variable [Coalgebra k V]

/-- Write the given coalgebra in the regular coordinates. -/
@[instance_reducible] def transfer : Coalgebra k H := (e.restrictScalars k).coalgebra k

theorem transfer_comul (a : H) :
    onBoth k e ((transfer k e).comul a) = comul (R := k) (e a) :=
  (onBoth k e).apply_symm_apply _

theorem transfer_equivariant : Equivariant (transfer k e).comul ↔ ModuleCoalgebra k H V := by
  have t (a b : H) :
      (transfer k e).comul (a*b) = Δ a * (transfer k e).comul b ↔
      comul (R := k) (a • e b) = operation k H V (Δ a) (comul (e b)) := by
    rw [← (onBoth k e).injective.eq_iff, transfer_comul, onBoth_mul, transfer_comul,
      ← e.map_smul]
    rfl
  exact ⟨fun h a v => by obtain ⟨b,rfl⟩ := e.surjective v; exact (t a b).mp (h a b),
    fun h a b => (t a b).mpr (h a _)⟩

theorem transfer_galois (z : T₂) :
    onBoth k e (canonical (transfer k e).comul z) =
      galoisMap k H V (onSecond k e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change _ = galoisMap k H V (a ⊗ₜ[k] e b)
    rw [canonical_tmul, onBoth_mul, transfer_comul, galoisMap_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem transfer_bijective :
    Function.Bijective (canonical (transfer k e).comul) ↔ Function.Bijective (galoisMap k H V) := by
  have t : onBoth k e ∘ canonical (transfer k e).comul =
      galoisMap k H V ∘ onSecond k e := funext (transfer_galois k e)
  rw [← Function.Bijective.of_comp_iff' (onBoth k e).bijective, t,
    Function.Bijective.of_comp_iff _ (onSecond k e).bijective]

end CatLib.ModuleObjects.Diagonal.Bar.Galois
