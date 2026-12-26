/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.TensorCategory.TensorPower
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.CategoryTheory.Conj
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # A tensor power of an object with trivial self-braiding that is the unit is central -/

namespace BraidRep

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

section Braided

variable [BraidedCategory D]

/-- The braiding of a tensor power of an object `g` with trivial self-braiding with `g` is the
rebracketing made of associators and unitors. -/
theorem braiding_tensorPow_hom_of_braiding_eq_id (g : D) (hβ : (β_ g g).hom = 𝟙 (g ⊗ g)) :
    ∀ n : ℕ, (β_ (tensorPowerObject g n) g).hom = (tensorPowerShift g n).hom
  | 0 => braiding_tensorUnit_left g
  | n + 1 => by
      change (β_ (g ⊗ tensorPowerObject g n) g).hom =
        (α_ g (tensorPowerObject g n) g).hom ≫ g ◁ (tensorPowerShift g n).hom
      rw [BraidedCategory.braiding_tensor_left_hom, hβ,
        braiding_tensorPow_hom_of_braiding_eq_id g hβ n, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id]

/-- A morphism from a tensor power of an object `g` with trivial self-braiding to the unit
may be moved from the left of `g` to its right. -/
theorem whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id (g : D)
    (hβ : (β_ g g).hom = 𝟙 (g ⊗ g)) (l : ℕ) (ψ : tensorPowerObject g l ⟶ 𝟙_ D) :
    ψ ▷ g ≫ (λ_ g).hom = (tensorPowerShift g l).hom ≫ g ◁ ψ ≫ (ρ_ g).hom := by
  have h := BraidedCategory.braiding_naturality_left ψ g
  rw [braiding_tensorUnit_left, braiding_tensorPow_hom_of_braiding_eq_id g hβ l] at h
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Braided

end BraidRep
