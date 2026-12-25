/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:49:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.SquareZeroForm
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Testing the adjunction in §5 on finite free algebras
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w


open scoped DualNumber CatLib.ModuleObjects.Dual

namespace SquareZero

variable (k : Type u) [CommRing k]

theorem regular_scalars :
    Function.Bijective (fun a : k => a • 𝟙 (ModuleCat.of k k)) := by
  constructor
  · intro a b h
    have e : a * 1 = b * 1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k =>
      f.hom (1 : k)) h
    simpa using e
  · intro f
    refine ⟨f.hom (1 : k), ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom (1 : k) * (x : k) = f.hom x
    rw [mul_comm]
    have e := f.hom.map_smul (x : k) (1 : k)
    change f.hom ((x : k) * 1) = x * f.hom (1 : k) at e
    rw [mul_one] at e
    exact e.symm

theorem module_criterion {L : Type*} [Ring L] [Algebra k L] (p : DualFamily k L) :
    Nonempty (forget k L (ModuleCat.{u} k) ⊣ p.free (ModuleCat.{u} k)) ↔ IsFrobenius k L :=
  p.right_iff_frobenius (ModuleCat.of k k) (regular_scalars k)

/-- In particular, even a commutative free ground algebra of rank three
can fail the right adjunction claimed just before Proposition 3. -/
theorem counterexample [Nontrivial k] :
    let p := DualFamily.ofProjective k (Plane k)
    Nonempty (p.free (ModuleCat.{u} k) ⊣ forget k (Plane k) (ModuleCat.{u} k)) ∧
    Nonempty (forget k (Plane k) (ModuleCat.{u} k) ⊣ p.cofree (ModuleCat.{u} k)) ∧
    ¬ Nonempty (forget k (Plane k) (ModuleCat.{u} k) ⊣ p.free (ModuleCat.{u} k)) := by
  intro p
  exact ⟨⟨p.adjunction _⟩, ⟨p.coadjunction _⟩, fun h =>
    not_frobenius k ((module_criterion k p).mp h)⟩

variable (C : Type*) [Category* C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] [HasCokernels C] in
/-- The distinction disappears for the dual numbers used in Proposition 4. -/
theorem dual_adjunction :
    let p := DualFamily.ofProjective k k[ε]
    Nonempty (p.free C ⊣ forget k k[ε] C) ∧ Nonempty (forget k k[ε] C ⊣ p.free C) := by
  intro p
  exact ⟨⟨p.adjunction _⟩, p.right_of_frobenius _ (dual_frobenius k)⟩

end SquareZero

end CatLib.ModuleObjects
