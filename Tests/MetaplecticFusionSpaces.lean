/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:28:11 +08:00
-/
import CatLib.FusionCategory.Braid.OddMetaplectic
import CatLib.FusionCategory.Braid.FusionSpaces

open CategoryTheory CatLib CatLib.Metaplectic CatLib.ArtinBraid

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {n : ℕ} {e : OddLabel n ≃ SimpleClass C}

example (h : HasOddRules k e) (X : C) (m : ℕ) (a : C) :
    (Set.range (homRep k a X m)).Finite :=
  (propertyF_of_odd_rules e h).homRep_finite k X m a

example (h : HasOddRules k e) (X : C) (m : ℕ) (a : C) :
    (Set.range fun b : GroupOn m => fun f : tensorPower X m ⟶ a =>
      (rep X m b).asIso.hom ≫ f).Finite :=
  (propertyF_of_odd_rules e h).into_finite X m a

#print axioms CatLib.Metaplectic.solvable_of_odd_rules
#print axioms CatLib.Metaplectic.propertyF_of_odd_rules
#print axioms CatLib.ArtinBraid.propertyF_iff_homRep
#print axioms CatLib.ArtinBraid.propertyF_iff_into
