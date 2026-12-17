/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:05:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidedCoinvariants
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Invariant columns act centrally on the graded multiplicity spaces

The degree-`a` part of the scalar algebra in §2 of Hexagon 2612.01644v2
is `Hom(𝟙, Bₐ)`. Its action on columns `U ⟶ Bᵦ` is obtained by tensoring
and multiplying. Taking `U = 𝟙` recovers the product on invariants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] (X : C)

/-- Degree `n` in the space of columns with source `U`. -/
abbrev columns (U : C) (n : ℕ) := U ⟶ obj X n

/-- Degree `n` in the ordinary invariant algebra. -/
abbrev invariants (n : ℕ) := columns X (𝟙_ C) n

variable [RigidCategory C] {U : C} {a b c : ℕ}

/-- Multiplying a column by an invariant of degree `a` raises its degree by `a`. -/
def act (r : invariants X a) (f : columns X U b) : columns X U (a+b) :=
  (λ_ U).inv ≫ (r ⊗ₘ f) ≫ mul X a b

/-- An invariant may equivalently multiply a column on the right. -/
theorem act_central (r : invariants X a) (f : columns X U b) :
    act X r f ≫ eqToHom (congrArg (obj X) (Nat.add_comm a b)) =
      (ρ_ U).inv ≫ (f ⊗ₘ r) ≫ mul X b a := by
  rw [act, Category.assoc, Category.assoc, ← braiding_mul, braiding_naturality_assoc,
    braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]

/-- Commutativity of scalar multiplication on the invariant columns. -/
theorem act_comm (r : invariants X a) (s : invariants X b) :
    act X r s ≫ eqToHom (congrArg (obj X) (Nat.add_comm a b)) = act X s r := by
  rw [act_central, act, unitors_inv_equal]

/-- The degree-zero column induced by the empty word is the left unit. -/
theorem act_unit (f : columns X U b) :
    act X (π X 0) f ≫ eqToHom (congrArg (obj X) (Nat.zero_add b)) = f := by
  rw [act, tensorHom_def', Category.assoc, Category.assoc, Category.assoc]
  change (λ_ U).inv ≫ (𝟙_ C) ◁ f ≫ π X 0 ▷ obj X b ≫ mul X 0 b ≫ _ = _
  rw [unit_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The degree-zero column is also the right unit on invariants. -/
theorem act_unit_right (r : invariants X a) : act X r (π X 0) = r := by
  rw [act, tensorHom_def, Category.assoc]
  change (λ_ _).inv ≫ r ▷ (𝟙_ C) ≫ obj X a ◁ π X 0 ≫ mul X a 0 = _
  rw [mul_unit]
  monoidal

/-- The invariant product acts by composition, up to the canonical
identification of degrees. -/
theorem act_assoc (r : invariants X a) (s : invariants X b) (f : columns X U c) :
    act X (act X r s) f ≫ eqToHom (congrArg (obj X) (Nat.add_assoc a b c)) =
      act X r (act X s f) := by
  calc
    _ = (λ_ U).inv ≫ (λ_ (𝟙_ C)).inv ▷ U ≫ ((r ⊗ₘ s) ⊗ₘ f) ≫
        mul X a b ▷ obj X c ≫ mul X (a+b) c ≫
          eqToHom (congrArg (obj X) (Nat.add_assoc a b c)) := by
      rw [act, act, tensorHom_def' _ f, tensorHom_def' _ f]
      simp only [comp_whiskerRight, Category.assoc]
      rw [whisker_exchange_assoc]
    _ = _ := by
      rw [mul_assoc, associator_naturality_assoc, act, act,
        tensorHom_def r, tensorHom_def r]
      monoidal

section Additive
variable [MonoidalPreadditive C]

theorem act_zero (r : invariants X a) : act X r (0 : columns X U b) = 0 := by
  simp [act]

theorem zero_act (f : columns X U b) : act X (0 : invariants X a) f = 0 := by
  simp [act]

theorem act_add (r : invariants X a) (f g : columns X U b) :
    act X r (f + g) = act X r f + act X r g := by
  simp [act, MonoidalPreadditive.tensor_add]

theorem add_act (r s : invariants X a) (f : columns X U b) :
    act X (r + s) f = act X r f + act X s f := by
  simp [act, MonoidalPreadditive.add_tensor]

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

theorem smul_act (t : k) (r : invariants X a) (f : columns X U b) :
    act X (t • r) f = t • act X r f := by
  simp only [act, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

theorem act_smul (t : k) (r : invariants X a) (f : columns X U b) :
    act X r (t • f) = t • act X r f := by
  simp only [act, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

end Additive
end CatLib.Frobenius.BraidCoinvariants
