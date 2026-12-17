/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:22 +08:00
-/
module

public import CatLib.TwoCategory.FullyFaithful
public import CatLib.TwoCategory.Image
public import CatLib.TwoCategory.ImageResolution

/-! # Local reconstruction from a generator -/

@[expose] public section
namespace CatLib.TwoCategory.Comparison
open CategoryTheory
variable {B : Type*} [Bicategory B] {G : B} (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- A module functor between the representables can be resolved through
functors factoring through the regular module. Idempotent completeness
of the original hom category then puts it in the essential image. -/
theorem essSurj (h : Generates G) (X Y : B) : (onHom G k X Y).EssSurj where
  mem_essImage F := by
    obtain ⟨n, a, b, i, r, total⟩ := h.resolution X
    obtain ⟨V, s, t, e, hv⟩ := imageResolution G k a b i r total F
    let := full k h X Y
    let := faithful k h X Y
    let := Abelian.hasFiniteBiproducts (C := X ⟶ Y)
    exact mem_essImage_of_resolution (onHom G k X Y) V s t e hv

/-- The comparison `X ↦ Hom(G,X)` at a generator is locally an equivalence.
This only needs generation, adjoints and local finite semisimplicity. -/
theorem locallyEquivalent (h : Generates G) (X Y : B) :
    ((pseudofunctor G k).mapFunctor X Y).IsEquivalence := by
  exact ⟨faithful k h X Y, full k h X Y, essSurj k h X Y⟩

end CatLib.TwoCategory.Comparison
