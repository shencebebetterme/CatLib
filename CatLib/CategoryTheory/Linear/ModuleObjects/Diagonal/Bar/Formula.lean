/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:07:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Maps
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Slots
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.IntervalAction


/-! # Order maps on bar algebras in tensor coordinates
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

theorem barAct_diagonal (g : Fin (n+1) →o Fin (m+1)) (a : H) :
    barAct k H g (diagonal k H n a) = interval k H (g ⊥) (g ⊤) a := by
  apply (equiv k H m).injective
  rw [equiv_barAct]
  exact act_diagonal g a

/-- Any monotone map carries an interval into the corresponding interval
of its target. -/
theorem barAct_interval (g : Fin (n+1) →o Fin (m+1)) {i j : Fin (n+1)} (h : i ≤ j) (a : H) :
    barAct k H g (interval k H i j a) = interval k H (g i) (g j) a := by
  apply (equiv k H m).injective
  rw [equiv_barAct]
  exact act_interval g h a

/-- Formula on the generating tensor factors. -/
theorem barAct_slot (g : Fin (n+1) →o Fin (m+1)) (i : Fin n) (a : H) :
    barAct k H g (slot k H i a) = interval k H (g i.castSucc) (g i.succ) a :=
  barAct_interval g (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le) a

/-- This formula characterizes the order map among algebra homomorphisms. -/
theorem barAct_unique (g : Fin (n+1) →o Fin (m+1))
    (s : power k H n →ₐ[k] power k H m)
    (h : ∀ (i : Fin n) (a : H), s (slot k H i a) = interval k H (g i.castSucc) (g i.succ) a) :
    s = barAct k H g :=
  slot_ext (fun i a => (h i a).trans (barAct_slot g i a).symm)

/-- In degree one the diagonal itself is an isomorphism. -/
def unary (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    H ≃ₐ[k] power k H 1 := (Algebra.TensorProduct.rid k k H).symm

theorem unary_eq (a : H) : unary k H a = slot k H 0 a := by
  rw [slot_zero]
  rfl

theorem diagonal_one (a : H) : diagonal k H 1 a = unary k H a :=
  (interval_total a).symm.trans (unary_eq a).symm

/-- Remove the final copy of k in degree two. -/
def binary (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    H ⊗[k] H ≃ₐ[k] power k H 2 :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[k] H) (unary k H)

theorem binary_tmul (a b : H) :
    binary k H (a ⊗ₜ[k] b) = slot k H 0 a * slot k H 1 b := by
  change pair a (unary k H b) = _
  rw [pair_factor, unary_eq]
  rfl

theorem diagonal_two (a : H) : diagonal k H 2 a = binary k H (comul (R := k) a) := by
  have e : diagonal k H 1 = (unary k H).toAlgHom := AlgHom.ext diagonal_one
  change Algebra.TensorProduct.map (AlgHom.id k H) (diagonal k H 1) (comul (R := k) a) = _
  rw [e]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar
