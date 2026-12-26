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

/-- A functor preserving simples induces a function on their isomorphism classes. -/
def map (F : C ⥤ D) (h : ∀ X, Simple X → Simple (F.obj X)) (i : SimpleClass C) : SimpleClass D :=
  have := h i.rep inferInstance
  of (F.obj i.rep)

/-- The choice of representatives does not affect the image class. -/
theorem map_of (F : C ⥤ D) (h : ∀ X, Simple X → Simple (F.obj X)) (X : C) [Simple X] :
    map F h (of X) = @of D _ _ (F.obj X) (h X inferInstance) :=
  haveI := h (of X).rep inferInstance
  haveI := h X inferInstance
  of_eq_iff.mpr ⟨F.mapIso (repOfIso X)⟩

/-- Compare a representative of the image class with the image of a representative. -/
def repMapIso (F : C ⥤ D) (h : ∀ X, Simple X → Simple (F.obj X)) (i : SimpleClass C) :
    (map F h i).rep ≅ F.obj i.rep :=
  have := h i.rep inferInstance
  repOfIso _

/-- A fully faithful functor preserving simples embeds the set of simple classes. -/
theorem map_injective (F : C ⥤ D) [F.Full] [F.Faithful] (h : ∀ X, Simple X → Simple (F.obj X)) :
    Function.Injective (map F h) := by
  intro i j e
  have iso := (repMapIso F h i).symm ≪≫ eqToIso (congrArg rep e) ≪≫ repMapIso F h j
  simpa using of_eq_iff.mpr ⟨F.preimageIso iso⟩

/-- Taking the class of an image respects composition. -/
theorem map_comp {E : Type*} [Category* E] [HasZeroMorphisms E]
    (F : C ⥤ D) (G : D ⥤ E) (h : ∀ X, Simple X → Simple (F.obj X))
    (g : ∀ Y, Simple Y → Simple (G.obj Y)) (i : SimpleClass C) :
    map G g (map F h i) = map (F ⋙ G) (fun X hX => g _ (h X hX)) i := by
  have := h i.rep inferInstance
  exact map_of G g (F.obj i.rep)

/-- Send a simple class across an equivalence by taking the class of its image. -/
def mapEquivalence (F : C ⥤ D) [F.IsEquivalence] : SimpleClass C → SimpleClass D :=
  map F (fun X _ => simple_obj F X)

/-- The representative of the image class is isomorphic to the image of the representative. -/
def mapRepIso (F : C ⥤ D) [F.IsEquivalence] (i : SimpleClass C) :
    (mapEquivalence F i).rep ≅ F.obj i.rep :=
  repMapIso F (fun X _ => simple_obj F X) i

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
