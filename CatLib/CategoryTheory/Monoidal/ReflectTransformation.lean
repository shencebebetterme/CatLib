/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:34:42 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Reflecting monoidal natural transformations

For a faithful lax monoidal functor `J` whose structure maps are epimorphisms,
the diagrams for `τ : F ⟶ G` can be checked after postcomposition with `J`.
If `J` is also full, every monoidal isomorphism `F ⋙ J ≅ G ⋙ J` descends uniquely.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.MonoidalCategory

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]

section Lax

variable {F G : A ⥤ B} [F.LaxMonoidal] [G.LaxMonoidal]
  (J : B ⥤ C) [J.LaxMonoidal] [J.Faithful] [Epi (ε J)] [∀ X Y, Epi (μ J X Y)]

/-- If `J` is faithful and `ε J` and all `μ J X Y` are epic, the monoidality
of `J(τ)` implies that of `τ`. Fullness and invertibility of `τ` are unnecessary. -/
theorem isMonoidal_of_whiskerRight (τ : F ⟶ G) [(whiskerRight τ J).IsMonoidal] :
    τ.IsMonoidal where
  unit := by
    apply J.map_injective
    apply (cancel_epi (ε J)).mp
    have h := NatTrans.IsMonoidal.unit (τ := whiskerRight τ J)
    simpa only [comp_ε, whiskerRight_app, J.map_comp, Category.assoc] using h
  tensor X Y := by
    apply J.map_injective
    apply (cancel_epi (μ J (F.obj X) (F.obj Y))).mp
    have h := NatTrans.IsMonoidal.tensor (τ := whiskerRight τ J) X Y
    simpa only [comp_μ, whiskerRight_app, J.map_comp, Category.assoc, μ_natural_assoc] using h

/-- For a fully faithful `J` with epic structure maps, there is a unique
monoidal isomorphism `e : F ≅ G` with `J(e_X) = i_X` for all `X`. -/
theorem existsUnique_monoidalIso_of_whiskerRight [J.Full] (i : F ⋙ J ≅ G ⋙ J)
    [i.hom.IsMonoidal] :
    ∃! e : F ≅ G, e.hom.IsMonoidal ∧ whiskerRight e.hom J = i.hom := by
  let ff := (FullyFaithful.ofFullyFaithful J).whiskeringRight A
  let e : F ≅ G := ff.preimageIso i
  have he : whiskerRight e.hom J = i.hom := ff.map_preimage _
  have : (whiskerRight e.hom J).IsMonoidal := he.symm ▸ ‹i.hom.IsMonoidal›
  refine ⟨e, ⟨isMonoidal_of_whiskerRight J e.hom, he⟩, ?_⟩
  intro e' he'
  exact Iso.ext (ff.map_injective (he'.2.trans he.symm))

end Lax

/-- A monoidal isomorphism `F ⋙ J ≅ G ⋙ J` descends through any fully faithful
strong monoidal functor `J`. -/
theorem monoidalIso_of_whiskerRight (F G : A ⥤ B) [F.Monoidal] [G.Monoidal]
    (J : B ⥤ C) [J.Monoidal] [J.Full] [J.Faithful] (i : F ⋙ J ≅ G ⋙ J)
    [i.hom.IsMonoidal] : ∃ e : F ≅ G, e.hom.IsMonoidal := by
  obtain ⟨e, ⟨h, _⟩, _⟩ := existsUnique_monoidalIso_of_whiskerRight J i
  exact ⟨e, h⟩

end CatLib
