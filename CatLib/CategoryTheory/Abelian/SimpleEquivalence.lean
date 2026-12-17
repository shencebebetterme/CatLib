/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:32:15 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite

/-! # Simple isomorphism classes under equivalence -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.SimpleClass

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Send a simple class across an equivalence by taking the class of its image. -/
def mapEquivalence (F : C ⥤ D) [F.IsEquivalence] (i : SimpleClass C) : SimpleClass D :=
  let _ := simple_obj F i.rep
  of (F.obj i.rep)

/-- The representative of the image class is isomorphic to the image of the representative. -/
def mapRepIso (F : C ⥤ D) [F.IsEquivalence] (i : SimpleClass C) :
    (mapEquivalence F i).rep ≅ F.obj i.rep :=
  let _ := simple_obj F i.rep
  repOfIso (F.obj i.rep)

/-- Any equivalence maps the set of simple isomorphism classes bijectively. -/
def equivOfEquivalence (e : C ≌ D) : SimpleClass C ≃ SimpleClass D where
  toFun := mapEquivalence e.functor
  invFun := mapEquivalence e.inverse
  left_inv i := by
    let _ := simple_obj e.inverse (mapEquivalence e.functor i).rep
    exact ((of_eq_iff (Y := i.rep)).mpr ⟨e.inverse.mapIso (mapRepIso e.functor i) ≪≫ (e.unitIso.app i.rep).symm⟩).trans i.of_rep
  right_inv j := by
    let _ := simple_obj e.functor (mapEquivalence e.inverse j).rep
    exact ((of_eq_iff (Y := j.rep)).mpr ⟨e.functor.mapIso (mapRepIso e.inverse j) ≪≫ e.counitIso.app j.rep⟩).trans j.of_rep

/-- A nonzero map from a simple representative to an object of class `j`
identifies its source label with `j`. -/
theorem eq_of_nonzero_to_iso_rep {E : Type*} [Category* E] [Abelian E]
    {i j : SimpleClass E} {X : E} (e : X ≅ j.rep) (f : i.rep ⟶ X) (hf : f ≠ 0) : i = j := by
  have h : f ≫ e.hom ≠ 0 := fun he => hf (by simpa using he =≫ e.inv)
  let : IsIso (f ≫ e.hom) := (isIso_iff_nonzero _).mpr h
  simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ e.hom)⟩

end CatLib.SimpleClass
