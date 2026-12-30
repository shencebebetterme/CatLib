/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:46:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.CategoryTheory.Linear.AdditiveEnvelope
public import CatLib.CategoryTheory.Linear.BilinearLift
public import CatLib.CategoryTheory.Semisimple.Projective

/-! # Recognizing a semisimple Deligne product by its exterior products

The Hom formula of EGNO, Proposition 1.11.2(iv), identifies the subcategory of
pure exterior products. In a semisimple target, finite direct sums of these
objects suffice to establish the right-exact universal property.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace CatLib

namespace RightExactBilinearFunctor

variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (J : RightExactBilinearFunctor k C D E)

/-- Right exactness makes each first-variable slice additive. -/
theorem additiveLeft (X : D) : (Prod.sectL C X ⋙ J.obj).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (J.property.1 X).1

/-- Right exactness makes each second-variable slice additive. -/
theorem additiveRight (P : C) : (Prod.sectR P D ⋙ J.obj).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (J.property.2 P).1

/-- Separate right exactness and linearity give bilinearity on pairs of arrows. -/
theorem isBilinear : LinearTensorProduct.IsBilinear J.obj k := by
  let := J.additiveLeft
  let := J.additiveRight
  let (X : D) : (Prod.sectL C X ⋙ J.obj).Linear k := (J.property.1 X).2
  let (P : C) : (Prod.sectR P D ⋙ J.obj).Linear k := (J.property.2 P).2
  exact LinearTensorProduct.IsBilinear.of_separate J.obj

end RightExactBilinearFunctor

namespace DeligneTensorProduct
universe v u
variable (k : Type*) [Field k] {C D P : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} P]
  [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
  [∀ X : C, Projective X] [∀ Y : D, Projective Y] [∀ Z : P, Projective Z]
attribute [local instance] Abelian.hasFiniteBiproducts

variable (J : LinearTensorProduct k C D ⥤ P) [J.Additive] [J.Linear k]

/-- The finite-sum model of the exterior product associated to `J`. -/
def exteriorOfGenerators : RightExactBilinearFunctor k C D P := by
  let E := LinearTensorProduct.exterior k C D
  let B := Mat_.embedding (LinearTensorProduct k C D)
  let L := Mat_.lift J
  refine ⟨E ⋙ B ⋙ L, ?_, ?_⟩
  · intro Y
    let H := (Prod.sectL C Y ⋙ E) ⋙ B ⋙ L
    exact ⟨(exact_of_all_projective H).2, inferInstanceAs (H.Linear k)⟩
  · intro X
    let H := (Prod.sectR X D ⋙ E) ⋙ B ⋙ L
    exact ⟨(exact_of_all_projective H).2, inferInstanceAs (H.Linear k)⟩

/-- On pure tensors the finite-sum construction is naturally isomorphic to `J`. -/
def exteriorOfGeneratorsIso :
    (exteriorOfGenerators k J).obj ≅ LinearTensorProduct.exterior k C D ⋙ J :=
  isoWhiskerLeft _ (Mat_.embeddingLiftIso J)

/-- If the pure tensor category embeds fully faithfully into a semisimple abelian
category `P` and generates it under finite sums, then `P` is a Deligne product.
The hypotheses concern only Hom spaces and objects of `P`. -/
def ofSemisimpleGenerators (hJ : J.FullyFaithful)
    (gen : ∀ Z : P, ∃ (n : ℕ) (s : Fin n → LinearTensorProduct k C D),
      Nonempty ((⨁ fun i => J.obj (s i)) ≅ Z)) : DeligneTensorProduct.{v,u} k C D P where
  tensor := exteriorOfGenerators k J
  universal A _ _ _ := by
    let E := LinearTensorProduct.exterior k C D
    let B := Mat_.embedding (LinearTensorProduct k C D)
    let L := Mat_.lift J
    let e := AdditiveEnvelope.equivalenceOfGenerators J hJ gen
    let : e.functor.Additive := inferInstanceAs L.Additive
    let : e.functor.Linear k := inferInstanceAs (L.Linear k)
    let T := exteriorOfGenerators k J
    let R := deligneRestriction k A T
    have bij (F G : RightExactLinearFunctor k P A) :
        Function.Bijective (R.map : (F ⟶ G) → (R.obj F ⟶ R.obj G)) := by
      let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
      let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
      let h₁ := (e.congrLeft (E := A)).fullyFaithfulInverse.homEquiv (X := F.obj) (Y := G.obj)
      have h₂ := (Function.bijective_iff_existsUnique _).2
        (AdditiveEnvelope.existsUnique_natTrans (F := L ⋙ F.obj) (G := L ⋙ G.obj))
      have h₃ := (Function.bijective_iff_existsUnique _).2
        (LinearTensorProduct.existsUnique_natTrans k (F := B ⋙ L ⋙ F.obj) (G := B ⋙ L ⋙ G.obj))
      have h := h₃.comp (h₂.comp h₁.bijective)
      refine ⟨?_, fun a => by
          obtain ⟨b, hb⟩ := h.2 a.hom
          exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩⟩
      intro f g eq
      apply ObjectProperty.hom_ext
      apply h.1
      exact congrArg (fun a : R.obj F ⟶ R.obj G => a.hom) eq
    refine { faithful := ⟨fun h => (bij _ _).1 h⟩, full := ⟨(bij _ _).2⟩, essSurj := ⟨fun H => ?_⟩ }
    let U := H.isBilinear.lift
    let V := Mat_.lift U
    let W := e.inverse ⋙ V
    refine ⟨⟨W, (exact_of_all_projective W).2, inferInstanceAs (W.Linear k)⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact isoWhiskerLeft E (isoWhiskerLeft B (e.funInvIdAssoc V) ≪≫ Mat_.embeddingLiftIso U) ≪≫
      H.isBilinear.exteriorIso

end DeligneTensorProduct
end CatLib
