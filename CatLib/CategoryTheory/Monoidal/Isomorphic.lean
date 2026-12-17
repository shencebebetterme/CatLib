/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:48:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-!
# Monoidal functors up to monoidal natural isomorphism

Composition preserves the relation `F ≅⊗ G`. Postcomposing with a fully
faithful strong monoidal functor also reflects it. These lemmas allow
cancellation and reassociation without choosing comparison maps globally.
-/

@[expose] public section
namespace CatLib
open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]

/-- There exists a monoidal natural isomorphism `F ≅ G`. -/
def MonoidallyIsomorphic (F G : A ⥤ B) [F.Monoidal] [G.Monoidal] : Prop :=
  ∃ i : F ≅ G, i.hom.IsMonoidal

namespace MonoidallyIsomorphic
variable {F G H : A ⥤ B} [F.Monoidal] [G.Monoidal] [H.Monoidal]

@[refl] theorem refl (F : A ⥤ B) [F.Monoidal] : MonoidallyIsomorphic F F :=
  ⟨Iso.refl F, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))⟩

@[symm] theorem symm (h : MonoidallyIsomorphic F G) : MonoidallyIsomorphic G F := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.symm, inferInstanceAs (NatTrans.IsMonoidal i.inv)⟩

@[trans] theorem trans (h : MonoidallyIsomorphic F G) (j : MonoidallyIsomorphic G H) :
    MonoidallyIsomorphic F H := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := j
  exact ⟨i ≪≫ k, inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ k.hom))⟩

theorem whiskerRight (h : MonoidallyIsomorphic F G) (L : B ⥤ C) [L.Monoidal] :
    MonoidallyIsomorphic (F ⋙ L) (G ⋙ L) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Functor.isoWhiskerRight i L,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight i.hom L))⟩

theorem whiskerLeft (h : MonoidallyIsomorphic F G) (L : C ⥤ A) [L.Monoidal] :
    MonoidallyIsomorphic (L ⋙ F) (L ⋙ G) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Functor.isoWhiskerLeft L i,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft L i.hom))⟩

theorem cancel (L : B ⥤ C) [L.Monoidal] [L.Full] [L.Faithful]
    (h : MonoidallyIsomorphic (F ⋙ L) (G ⋙ L)) : MonoidallyIsomorphic F G := by
  obtain ⟨i, hi⟩ := h
  exact monoidalIso_of_whiskerRight F G L i

theorem assoc (L : A ⥤ B) (S : B ⥤ C) (T : C ⥤ D) [L.Monoidal] [S.Monoidal] [T.Monoidal] :
    MonoidallyIsomorphic ((L ⋙ S) ⋙ T) (L ⋙ S ⋙ T) :=
  ⟨Functor.associator L S T, inferInstanceAs (NatTrans.IsMonoidal (Functor.associator L S T).hom)⟩

theorem rightUnitor (F : A ⥤ B) [F.Monoidal] : MonoidallyIsomorphic (F ⋙ 𝟭 B) F :=
  ⟨F.rightUnitor, inferInstanceAs (NatTrans.IsMonoidal F.rightUnitor.hom)⟩

theorem counit (e : A ≌ B) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    MonoidallyIsomorphic (e.inverse ⋙ e.functor) (𝟭 B) := by
  let := e.inverseMonoidal
  exact ⟨e.counitIso, inferInstanceAs e.counit.IsMonoidal⟩

theorem unit (e : A ≌ B) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    MonoidallyIsomorphic (𝟭 A) (e.functor ⋙ e.inverse) := by
  let := e.inverseMonoidal
  exact ⟨e.unitIso, inferInstanceAs e.unit.IsMonoidal⟩

end MonoidallyIsomorphic
end CatLib
