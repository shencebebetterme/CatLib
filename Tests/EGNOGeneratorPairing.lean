/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:46:24 +08:00
-/
import CatLib.CategoryTheory.Abelian.GeneratorPairingSeparator

open CategoryTheory CategoryTheory.Limits CatLib.GeneratorPairing

noncomputable section

section General

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {U V Q : C} (β : (Q ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ Q)) (h : Balanced β)
  (gen : GeneratesProjectives Q)

example {P R : C} [Projective P] [Projective R] (f : P ⟶ R) (g : R ⟶ V) (x : U ⟶ P) :
    extend β h gen P (f ≫ g) x = extend β h gen R g (x ≫ f) :=
  extend_natural β h gen f g x

example [Projective Q] : extend β h gen Q = β := extend_generator β h gen

end General

section Separator

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {U Q : C} (sep : IsSeparator Q) [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  (β : (Q ⟶ U) ≃ₗ[k] Module.Dual k (U ⟶ Q)) (h : Balanced β)

/-- The unimodular application has the same object U at both ends. -/
example (P : C) [Projective P] : (P ⟶ U) ≃ₗ[k] Module.Dual k (U ⟶ P) :=
  extend β h (generatesProjectives_of_separator k sep (fun _ _ => inferInstance)) P

end Separator

#print axioms CatLib.GeneratorPairing.equiv
#print axioms CatLib.GeneratorPairing.equiv_natural
#print axioms CatLib.GeneratorPairing.equiv_independent
#print axioms CatLib.GeneratorPairing.extend
#print axioms CatLib.GeneratorPairing.extend_natural
#print axioms CatLib.GeneratorPairing.extend_generator
#print axioms CatLib.GeneratorPairing.extend_unique
#print axioms CatLib.GeneratorPairing.generatesProjectives_of_separator
