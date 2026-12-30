/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:44:42 +08:00
-/
import CatLib.CategoryTheory.Bicategory.HomModule.Reconstruction
import CatLib.TwoCategory.Connected

/-! # Reconstruction and its two independent hypotheses

The comparison is locally an equivalence at a generator without
any assumption about splitting monads. Splittings imply essential
surjectivity on objects without the generator hypothesis.
-/

open CategoryTheory Bicategory CatLib CatLib.TwoCategory
universe w v u t

section Local
variable {B : Type u} [Bicategory.{w,v} B] {G X Y : B}

example (h : Generates G) {p q : X ⟶ Y} {s t : p ⟶ q}
    (e : ∀ a : G ⟶ X, a ◁ s = a ◁ t) : s = t := h.hom_ext e

example (h : Generates G) [Balanced (X ⟶ Y)] {p q : X ⟶ Y}
    (u : p ⟶ q) (e : ∀ b : Y ⟶ G, IsIso (u ▷ b)) :
    IsIso u := (h.isIso_iff_whiskerRight u).mpr e

variable (k : Type t) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

example (h : Generates G) {p q : X ⟶ Y}
    (T : (Comparison.onHom G k X Y).obj p ⟶ (Comparison.onHom G k X Y).obj q) :
    ∃! η : p ⟶ q, (Comparison.onHom G k X Y).map η = T := by
  let F := Comparison.fullyFaithful k h X Y
  exact ⟨F.preimage T, F.map_preimage T, fun _ e => F.map_injective (e.trans (F.map_preimage T).symm)⟩

example [HasAdjoints B] (h : Generates G) (F : Comparison.obj G k X ⟶ Comparison.obj G k Y) :
    ∃ f : X ⟶ Y, Nonempty ((Comparison.pseudofunctor G k).map f ≅ F) := by
  let := Comparison.locallyEquivalent k h X Y
  let E := (Comparison.pseudofunctor G k).mapFunctor X Y
  exact ⟨E.objPreimage F, ⟨E.objObjPreimageIso F⟩⟩
end Local

section Global
variable {B : Type u} [Bicategory.{w,max v w} B]
    (k : Type t) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

example [LocallyFiniteSemisimple k B] [HasAdjoints B] (G : B)
    (hc : IsCondensationComplete B) (M : ModCat.{w,max v w} k (G ⟶ G)) :
    ∃ X : B, Nonempty (Bicategory.Equivalence (Comparison.obj G k X) M) :=
  Comparison.essentiallySurjective k G hc M

example [FiniteSemisimple k B] {G : B} (h : Generates G) (X : B) :
    ((Comparison.reconstruction k h).functor.obj X).carrier = (G ⟶ X) := rfl

example [FiniteSemisimple k B] (hc : Connected B) (G : B) [SimpleObject G] :
    Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G)) :=
  Comparison.reconstructionAtSimple k hc G

example [Bicategory.Strict B] {G : Gray.MonoidStructure B}
    (h : Gray.IsFusion k G) (hc : Connected B) (X Y : B) :
    ((h.reconstruction hc).functor.mapFunctor X Y).IsEquivalence :=
  (h.reconstruction hc).isBiequivalence.onHom X Y
end Global

/-- Reconstruct with independent universes and only preadditive hom categories.
The resulting biequivalence is linear for the componentwise module structure. -/
example (k : Type t) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type u) [Bicategory.{w,v} B] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] (h : IsFiniteSemisimpleTwoCategory B k) :
    ∃ (A : Type (max v w)) (_ : Category.{w} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (_ : AdmitsMultifusion k A) (E : Biequivalence B (SemisimpleModuleCat.{w,max v w} k A)),
      E.functor.IsLinear k ∧ ∀ {X Y : B} {f g : X ⟶ Y} (η θ : f ⟶ g) (c : k),
        RightModuleFunctor.natTrans (E.functor.map₂ (η + c • θ)) =
          RightModuleFunctor.natTrans (E.functor.map₂ η) +
            c • RightModuleFunctor.natTrans (E.functor.map₂ θ) := by
  obtain ⟨A, cat, add, lin, mon, madd, mlin, mf, F, hmap, hlin, he⟩ :=
    exists_multifusion_equivalence_semisimpleModuleCat k B h
  exact ⟨A, cat, add, lin, mon, madd, mlin, mf, ⟨F, he⟩, hlin, hmap⟩

#print axioms exists_multifusion_equivalence_semisimpleModuleCat

#print axioms Generates.hom_ext
#print axioms Generates.cohom_ext
#print axioms Generates.faithful
#print axioms Generates.cofaithful
#print axioms Generates.isIso_iff_whiskerLeft
#print axioms Generates.isIso_iff_whiskerRight
#print axioms Condensation.descend
#print axioms Condensation.descend_whisker
#print axioms Condensation.whisker_descend
#print axioms Comparison.app_eq_of_resolution
#print axioms Comparison.app_comp_of_agree
#print axioms Comparison.app_of_agree
#print axioms Comparison.existsUnique_cell
#print axioms Comparison.fullyFaithful
#print axioms mem_essImage_of_resolution
#print axioms Comparison.imageResolution
#print axioms Comparison.essSurj
#print axioms Comparison.locallyEquivalent
#print axioms internalHomOfAdjunction
#print axioms SeparableAdjunction.internalHom_eval_epi
#print axioms SeparableAdjunction.endAlgebra_one
#print axioms SeparableAdjunction.endAlgebra_mul
#print axioms SeparableSplitting.algebraIso
#print axioms reconstructionOfEpiEval
#print axioms rightModulesEquivalence
#print axioms SeparableSplitting.moduleEquivalence
#print axioms Comparison.essentiallySurjective
#print axioms Comparison.reconstructionOfSplittings
#print axioms Comparison.reconstruction
#print axioms Comparison.exists_reconstruction
#print axioms Comparison.reconstructionAtSimple
#print axioms Gray.IsFusion.reconstruction
#print axioms Gray.IsFusion.reconstruction_obj
