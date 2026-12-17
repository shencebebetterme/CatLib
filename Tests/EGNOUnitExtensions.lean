/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:12:10 +08:00
-/
import CatLib.CategoryTheory.Abelian.UnitExtensionsSemisimple

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CatLib

attribute [local instance] Abelian.hasFiniteBiproducts

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section ArbitraryExtensions

variable [HasExt.{w} C] (X Y : C)

example (e : Ext X Y 1) :
    ∃ (V : C) (i : Y ⟶ V) (p : V ⟶ X) (w : i ≫ p = 0)
      (h : (ShortComplex.mk i p w).ShortExact), h.extClass = e :=
  exists_shortExact_of_ext_one e

example (split : ∀ {V : C} (i : Y ⟶ V) (p : V ⟶ X) (w : i ≫ p = 0),
    (ShortComplex.mk i p w).ShortExact → IsSplitEpi p) (e : Ext X Y 1) : e = 0 := by
  have := subsingleton_ext_one_of_split X Y split
  exact Subsingleton.elim _ _

end ArbitraryExtensions

variable (U : C) (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ U))
    (split : ∀ {V : C} (i : U ⟶ V) (p : V ⟶ U) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → IsSplitEpi p)
    (finite : ∀ X : C, HasFiniteLength X)

include split in
example [EnoughProjectives C] :
    letI := hasExt_of_enoughProjectives.{v} C
    Subsingleton (Ext.{v} U U 1) := by
  let := hasExt_of_enoughProjectives.{v} C
  exact subsingleton_ext_one_of_split U U split

include unique split finite

example (X : C) : IsFiniteSemisimple X :=
  isFiniteSemisimple_of_unique_simple_of_split U unique split finite X

example (X : C) : ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => U) :=
  exists_iso_biproduct_of_unique_simple_of_split U unique split finite X

#print axioms exists_epi_killing_ext
#print axioms exists_shortExact_of_ext_one
#print axioms extClass_eq_zero_of_isSplitEpi
#print axioms splitting_of_extClass_eq_zero
#print axioms subsingleton_ext_one_of_split
#print axioms isFiniteSemisimple_of_ext_one_simples
#print axioms isFiniteSemisimple_of_unique_simple_of_split
#print axioms exists_iso_biproduct_of_unique_simple_of_split
