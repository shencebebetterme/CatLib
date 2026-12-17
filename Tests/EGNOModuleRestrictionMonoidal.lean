/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:14:06 +08:00
-/
import CatLib.TensorCategory.Module.RestrictionMonoidal

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open CatLib.RestrictAction

#check actionLeft_additive
#check actionLeft_linear
#check restrictionExact_additive
#check restrictionExact_linear
#check restrictionExact_monoidal
#print axioms actionLeft_additive
#print axioms actionLeft_linear
#print axioms restrictionExact_additive
#print axioms restrictionExact_linear
#print axioms restrictionUnitIso
#print axioms restrictionExact_monoidal

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] (M : Type*) [Category* M] [MonoidalLeftAction B M]
    (k : Type*) [Field k] [Abelian M] [Linear k M]
    [∀ X : B, (actionLeft M X).Additive] [∀ X : B, (actionLeft M X).Linear k]

example :
    letI := RestrictAction.action e M
    let F := restrictionExact e M M k
    Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear k := by
  let := RestrictAction.action e M
  exact ⟨⟨inferInstance⟩, inferInstance, inferInstance⟩
