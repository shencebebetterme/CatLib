/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:51:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Transporting labels through equivalences with chosen models -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.SimpleClass

variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms A] [HasZeroMorphisms B]

theorem equivOfEquivalence_trans (F : C ≌ A) (G : A ≌ D) (i : SimpleClass C) :
    equivOfEquivalence (F.trans G) i =
      equivOfEquivalence G (equivOfEquivalence F i) :=
  (map_comp F.functor G.functor (fun X _ => simple_obj F.functor X)
    (fun Y _ => simple_obj G.functor Y) i).symm

/-- A comparison of the images in two auxiliary categories transports
back to a comparison with the prescribed action on simple labels. -/
theorem transport_label (F : C ≌ A) (G : D ≌ B) (E : A ≌ B)
    {i : SimpleClass C} {j : SimpleClass D}
    (h : equivOfEquivalence E (equivOfEquivalence F i) = equivOfEquivalence G j) :
    equivOfEquivalence ((F.trans E).trans G.symm) i = j := by
  rw [equivOfEquivalence_trans,equivOfEquivalence_trans,h]
  exact (equivOfEquivalence G).symm_apply_apply j

end CatLib.SimpleClass
