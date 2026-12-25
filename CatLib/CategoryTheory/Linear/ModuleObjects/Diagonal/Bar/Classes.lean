/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:20:37 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Twists


/-! # Second cohomology by normalized twists and normalized gauges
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

/-- A normalized solution of the twist equation. -/
abbrev Twist := {x : (T₂)ˣ // TwistEquation k x ∧ Normalized k x}

/-- Cohomology defined using all automorphisms on the usual tensor powers. -/
abbrev H₂ := Cohomology (group_one_commutative U) (le_refl 1)

instance hTwoOne : One (H₂ k H) :=
  instOneCohomology (group_one_commutative U) (m := 1) (le_refl 1)

def classes : Cohomology (groupComm k H) (le_refl 1) ≃ H₂ k H :=
  (groupComparison k H).classes (groupComm k H) (group_one_commutative U) (le_refl 1) (le_refl 1)

variable {k H}

theorem twist_normalization (x : (T₂)ˣ) (hx : TwistEquation k x) :
    ∃ (y : Twist k H) (a : Hˣ), (a.val ⊗ₜ[k] a.val) * x.val = y.val.val * Δ a.val := by
  obtain ⟨z,hz,nz,e⟩ := exists_normal_two (groupComm k H) (le_refl 1) ((binary_cycle x).mpr hx)
  obtain ⟨y,rfl⟩ := (binaryUnit k H).surjective z
  exact ⟨⟨y,(binary_cycle y).mp hz, (binary_normal y).mp nz⟩, (binary_gauge x y).mp e⟩

/-- The associated cohomology class on the forgetful functor. -/
def twistClass (x : Twist k H) : H₂ k H :=
  classes k H (Cosimplicial.classOf (groupComm k H) (le_refl 1)
    ⟨binaryUnit k H x.val, (binary_cycle _).mpr x.property.1⟩)

theorem twistClass_eq (x y : Twist k H) :
    twistClass x = twistClass y ↔
      ∃ a : Hˣ, ε a.val = 1 ∧ (a.val ⊗ₜ[k] a.val) * x.val.val = y.val.val * Δ a.val := by
  rw [twistClass, twistClass, (classes k H).injective.eq_iff, classOf_eq]
  exact normal_binary_gauge x.val y.val x.property.2 y.property.2

theorem twistClass_surjective : Function.Surjective (twistClass (k := k) (H := H)) := by
  intro z
  obtain ⟨b,rfl⟩ := (classes k H).surjective z
  obtain ⟨⟨x,hx⟩,nx,rfl⟩ := representative_normal (groupComm k H) (le_refl 1) b
  obtain ⟨y,rfl⟩ := (binaryUnit k H).surjective x
  exact ⟨⟨y,(binary_cycle y).mp hx, (binary_normal y).mp nx⟩,rfl⟩

variable (k H)

/-- Equivalence by a unit of counit one, expressed inside H ⊗ H. -/
def twistSetoid : Setoid (Twist k H) where
  r x y := ∃ a : Hˣ, ε a.val = 1 ∧ (a.val ⊗ₜ[k] a.val) * x.val.val = y.val.val * Δ a.val
  iseqv := {
    refl := fun x => (twistClass_eq x x).mp rfl
    symm := fun h => (twistClass_eq _ _).mp ((twistClass_eq _ _).mpr h).symm
    trans := fun h e => (twistClass_eq _ _).mp
      (((twistClass_eq _ _).mpr h).trans ((twistClass_eq _ _).mpr e)) }

/-- The normalized description is both surjective and faithful on classes. -/
def twistEquiv : Quotient (twistSetoid k H) ≃ H₂ k H :=
  Equiv.ofBijective (Quotient.lift twistClass (fun x y => (twistClass_eq x y).mpr)) (by
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ x y => exact fun e => Quotient.sound ((twistClass_eq x y).mp e)
    · intro z
      obtain ⟨x,rfl⟩ := twistClass_surjective z
      exact ⟨Quotient.mk _ x,rfl⟩)

end CatLib.ModuleObjects.Diagonal.Bar
