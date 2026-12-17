/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:15:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaReverse
public import CatLib.TensorCategory.Module.RestrictionMonoidal

/-! # Changing the acting category of a Morita witness (EGNO 7.12.18)

A tensor equivalence induces a tensor equivalence on module endofunctors
by restriction. The same witness category therefore implements the
comparison for the new acting category.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open RestrictAction
set_option backward.isDefEq.respectTransparency false

variable {A B D M : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
    [Category* D] [MonoidalCategory D] [Category* M] [MonoidalLeftAction B M]
    {k : Type*} [Field k] [Abelian M] [Linear k M] [Abelian D] [Linear k D]

/-- Restrict a Morita comparison along a tensor equivalence of acting categories. -/
def restrictAlong (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence]
    (t : MoritaDualEquivalence (C := B) (D := D) k M) :
    letI := action e M
    MoritaDualEquivalence (C := A) (D := D) k M := by
  letI := action e M
  let := restrictionExact_isEquivalence e M M k
  let r := (restrictionExact e M M k).asEquivalence
  let : r.functor.Monoidal := restrictionExact_monoidal e M k
  exact {
    equiv := t.equiv.trans (reversedEquivalence r)
    monoidal := inferInstanceAs (t.equiv.functor ⋙ (reversedEquivalence r).functor).Monoidal
    linear r f g m := t.linear r f g m }

variable (k) in
/-- A tensor equivalence to the category of module endofunctors in
diagrammatic composition order yields the comparison in Definition 7.12.17. -/
def ofEndEquivalence [∀ X : B, (actionLeft M X).Additive] [∀ X : B, (actionLeft M X).Linear k]
    (t : D ≌ RightExactModuleFunctor B M M k) [t.functor.Monoidal] [t.functor.Linear k] :
    MoritaDualEquivalence (C := B) (D := D) k M where
  equiv := reversedEquivalence t
  linear r f g m := by
    let : t.functor.Additive := Functor.additive_of_preserves_binary_products _
    change (t.functor.map (r • f + g)).hom.hom.app m = _
    rw [t.functor.map_add, t.functor.map_smul]
    rfl

end CatLib.MoritaDualEquivalence
