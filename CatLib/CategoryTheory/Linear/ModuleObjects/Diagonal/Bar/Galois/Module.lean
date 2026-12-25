/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:30:36 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Canonical
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Counit


/-! # The canonical map for a module coalgebra on any carrier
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

variable (k H V)

/-- Act with the two tensor factors separately. -/
def operation : T₂ →ₗ[k] V ⊗[k] V →ₗ[k] V ⊗[k] V :=
  let p := (Algebra.lsmul k k V : H →ₐ[k] Module.End k V).toLinearMap
  TensorProduct.map₂ p p

variable {k H V}

theorem operation_tmul (a b : H) (x y : V) :
    operation k H V (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y) := rfl

variable (k H V) [Coalgebra k V]

/-- Compatibility of the comultiplication with the diagonal action.
We make no separate counit hypothesis. -/
def ModuleCoalgebra : Prop :=
  ∀ (a : H) (v : V), comul (R := k) (a • v) = operation k H V (Δ a) (comul v)

/-- The map h ⊗ v ↦ (h ⊗ 1) Δ(v) of §8. -/
def galoisMap : H ⊗[k] V →ₗ[k] V ⊗[k] V :=
  (TensorProduct.lift (operation k H V)).comp (TensorProduct.map
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)).toLinearMap
    (comul (R := k)))

variable {k H V}

theorem galoisMap_tmul (a : H) (v : V) :
    galoisMap k H V (a ⊗ₜ[k] v) = operation k H V (a ⊗ₜ[k] 1) (comul v) := rfl

theorem galoisMap_formula (a : H) (v : V) :
    galoisMap k H V (a ⊗ₜ[k] v) =
      (Algebra.lsmul k k V a).rTensor V (comul (R := k) v) := by
  rw [galoisMap_tmul]
  generalize comul (R := k) v = t
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [operation_tmul, one_smul]; rfl
  | add b c hb hc => rw [map_add, map_add, hb, hc]

end CatLib.ModuleObjects.Diagonal.Bar.Galois
