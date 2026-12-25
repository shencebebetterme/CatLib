/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:56:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Representation
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic


/-! # The regular representation and maps out of it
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

/-- All ground modules, in the universe containing the algebra. -/
abbrev Ground (k : Type u) [CommRing k] := ModuleCat.{u} k

local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)

variable (k H)

/-- A left module over the bialgebra, on any ground module. -/
abbrev Modules := ModuleObjects k H (ModuleCat.{u} k)

/-- Algebra comparison with the endomorphisms of the underlying module. -/
def endEquiv (M : 𝒱) : End M ≃ₐ[k] Module.End k M where
  __ := ModuleCat.endRingEquiv M
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

/-- The regular action by left multiplication. -/
def regular : 𝒞 :=
  ⟨ModuleCat.of k H, (endEquiv k (ModuleCat.of k H)).symm.toAlgHom.comp (Algebra.lmul k H)⟩

theorem regular_apply (a b : H) :
    ((regular k H).ρ a).asHom.hom b = a * b := rfl

variable {k H} (X : Modules k H)

/-- Send the generator of the regular representation to the chosen vector. -/
def fromReg (x : X.obj) : regular k H ⟶ X := by
  let v : H →ₗ[k] X.obj :=
    (LinearMap.applyₗ (R := k) x).comp (((endEquiv k X.obj).toAlgHom.comp X.ρ).toLinearMap)
  refine ⟨ModuleCat.ofHom v, fun a => ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (X.ρ (a * (show H from b))).asHom.hom x = (X.ρ a).asHom.hom ((X.ρ b).asHom.hom x)
  rw [map_mul]
  rfl

@[simp] theorem fromReg_one (x : X.obj) : (hom (fromReg X x)).hom (1 : H) = x := by
  change (X.ρ 1).asHom.hom x = _
  rw [map_one]
  rfl

variable (k H)

abbrev regulars (n : ℕ) : Fin n → 𝒞 := fun _ => regular k H

/-- The word of regular modules has the bar algebra as carrier. -/
def carrier : (n : ℕ) → power k H n ≃ₗ[k] (word (regulars k H n)).obj
  | 0 => LinearEquiv.refl k k
  | n+1 => TensorProduct.congr (LinearEquiv.refl k H) (carrier n)

/-- The unit vector in the product of regular representations. -/
def vector (n : ℕ) : (word (regulars k H n)).obj := carrier k H n 1

theorem vector_succ (n : ℕ) : vector k H (n+1) = (1 : H) ⊗ₜ[k] vector k H n :=
  TensorProduct.congr_tmul _ _ _ _

end CatLib.ModuleObjects.Diagonal.Bar
