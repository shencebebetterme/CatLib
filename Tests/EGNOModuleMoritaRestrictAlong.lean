/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:16:17 +08:00
-/
import CatLib.TensorCategory.Module.MoritaRestrictAlong

open CategoryTheory MonoidalCategory MonoidalOpposite CatLib

#check MoritaDualEquivalence.restrictAlong
#check MoritaDualEquivalence.ofEndEquivalence
#print axioms MoritaDualEquivalence.restrictAlong
#print axioms MoritaDualEquivalence.ofEndEquivalence

example {A B D M : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
    [Category* D] [MonoidalCategory D] [Category* M] [MonoidalLeftAction B M]
    {k : Type*} [Field k] [Abelian M] [Linear k M] [Abelian D] [Linear k D]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence]
    (t : MoritaDualEquivalence (C := B) (D := D) k M) :
    letI := RestrictAction.action e M
    Nonempty (MoritaDualEquivalence (C := A) (D := D) k M) :=
  ⟨t.restrictAlong e⟩
