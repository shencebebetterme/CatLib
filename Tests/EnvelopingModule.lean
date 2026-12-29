/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:15:02 +08:00
-/
module

import CatLib.FusionCategory.Morita.EnvelopingModule

/-! # The restrictions and comparison of an enveloping action -/

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open CatLib.BimoduleCategory.Sections
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
universe v

section
variable {C D E N : Type*} [Category* C] [Category* D] [Category* E] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalLeftAction E N]
    (J : C × Dᴹᵒᵖ ⥤ E) [J.Monoidal]

local notation "F" => J ⋙ curriedActionMop E N

example (X : C) (Y : D) (m : N) :
    letI := left (F)
    letI := right (F)
    X ⊙ₗ (m ⊙ᵣ Y) = J.obj (X,𝟙_ Dᴹᵒᵖ) ⊙ₗ (J.obj (𝟙_ C,mop Y) ⊙ₗ m) := rfl

example (X : C) (Y : D) (m : N) :
    letI := left (F)
    letI := right (F)
    J.obj (X,mop Y) ⊙ₗ m ≅ (X ⊙ₗ m) ⊙ᵣ Y :=
  ((presentation (F)).iso (X,mop Y)).unmop.app m
end

example {k : Type*} [Field k] {C D E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [J.Monoidal] (p : TensorCategory.IsDeligneProduct k J)
    (N : Type v) [Category.{v} N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] [MonoidalLeftAction E N] [LinearModuleCategory E N k]
    (s : ∀ n : N, IsFiniteSemisimple n) :
    ∃ (M : FiniteSemisimpleBimoduleCategory.{v,v} k C D)
      (_ : MonoidalLeftAction E M.carrier) (_ : LinearModuleCategory E M.carrier k),
      Nonempty (ModuleEquivalence E N M.carrier) ∧
      Nonempty (PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
        (J ⋙ curriedActionMop E M.carrier)) :=
  FiniteSemisimpleBimoduleCategory.exists_of_enveloping p N s

#print axioms CatLib.FiniteSemisimpleBimoduleCategory.exists_of_enveloping
