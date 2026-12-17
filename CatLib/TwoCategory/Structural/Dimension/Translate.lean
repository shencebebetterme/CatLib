/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:54 +08:00
-/
module

public import CatLib.TwoCategory.Fusion
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Tensor translation by a two-sided invertible object

A pseudofunctor commutes with precomposition and postcomposition up
to its compositor. Thus tensoring by equivalent objects has equivalent
effects on hom categories. The associativity and unit laws then give
a biequivalence for left translation by a tensor-invertible object.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Functor
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

section Composition
variable {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D) {X Y Z : B}

/-- Mapping a left whisker and left whiskering the image are naturally isomorphic. -/
def mapPrecomp (a : X ⟶ Y) (Z : B) :
    precomp Z a ⋙ F.mapFunctor X Z ≅ F.mapFunctor Y Z ⋙ precomp (F.obj Z) (F.map a) :=
  NatIso.ofComponents (fun f => F.mapComp a f) <| by
    intro f g η
    change F.map₂ (a ◁ η) ≫ (F.mapComp a g).hom =
      (F.mapComp a f).hom ≫ F.map a ◁ F.map₂ η
    rw [F.map₂_whisker_left]
    simp

/-- Mapping a right whisker and right whiskering the image are naturally isomorphic. -/
def mapPostcomp (X : B) (b : Y ⟶ Z) :
    postcomp X b ⋙ F.mapFunctor X Z ≅ F.mapFunctor X Y ⋙ postcomp (F.obj X) (F.map b) :=
  NatIso.ofComponents (fun f => F.mapComp f b) <| by
    intro f g η
    change F.map₂ (η ▷ b) ≫ (F.mapComp g b).hom =
      (F.mapComp f b).hom ≫ F.map₂ η ▷ F.map b
    rw [F.map₂_whisker_right]
    simp

end Composition

namespace Gray
open Bicategory.Prod
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)
    {A A' : B} (f : A ⟶ A') (X Y : B)

/-- The two orders of moving across the left coordinate of the product
bicategory are naturally isomorphic in the right coordinate. -/
def changeFactor :
    (sectR A' B).mapFunctor X Y ⋙ precomp (A',Y) (show (A,X) ⟶ (A',X) from (f,𝟙 X)) ≅
    (sectR A B).mapFunctor X Y ⋙ postcomp (A,X) (show (A,Y) ⟶ (A',Y) from (f,𝟙 Y)) :=
  NatIso.ofComponents (fun g => ((ρ_ f) ≪≫ (λ_ f).symm).prod ((λ_ g) ≪≫ (ρ_ g).symm)) <| by
    intro g h t
    apply Prod.ext
    · change f ◁ 𝟙 (𝟙 A') ≫ (ρ_ f).hom ≫ (λ_ f).inv =
        ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 (𝟙 A) ▷ f
      simp
    · change 𝟙 X ◁ t ≫ (λ_ h).hom ≫ (ρ_ h).inv =
        ((λ_ g).hom ≫ (ρ_ g).inv) ≫ t ▷ 𝟙 Y
      rw [leftUnitor_naturality_assoc, Category.assoc, rightUnitor_inv_naturality]

/-- Changing the left factor by `f` intertwines tensor translations by
precomposition and postcomposition with `f ⊗ 𝟙`. -/
def translationIso :
    (leftTensor G A').mapFunctor X Y ⋙ precomp (G.tensor.obj (A',Y)) (G.map f (𝟙 X)) ≅
    (leftTensor G A).mapFunctor X Y ⋙ postcomp (G.tensor.obj (A,X)) (G.map f (𝟙 Y)) :=
  (isoWhiskerLeft ((sectR A' B).mapFunctor X Y)
    (mapPrecomp G.tensor (show (A,X) ⟶ (A',X) from (f,𝟙 X)) (A',Y))).symm ≪≫
    isoWhiskerRight (changeFactor f X Y) (G.tensor.mapFunctor (A,X) (A',Y)) ≪≫
    isoWhiskerLeft ((sectR A B).mapFunctor X Y)
      (mapPostcomp G.tensor (A,X) (show (A,Y) ⟶ (A',Y) from (f,𝟙 Y)))

/-- Translation by an object equivalent to the unit induces local equivalences. -/
theorem leftTensor_of_equivalent_unit (e : Bicategory.Equivalence A G.unit) :
    ((leftTensor G A).mapFunctor X Y).IsEquivalence := by
  let a := mapEquivalence (rightTensor G X) e
  let b := mapEquivalence (rightTensor G Y) e
  let : (precomp (G.tensor.obj (G.unit,Y)) (G.map e.hom (𝟙 X))).IsEquivalence :=
    (precompInvEquivalence (reverse a) _).isEquivalence_functor
  let : (postcomp (G.tensor.obj (A,X)) (G.map e.hom (𝟙 Y))).IsEquivalence :=
    (postcompEquivalence b _).isEquivalence_functor
  let : ((leftTensor G G.unit).mapFunctor X Y).IsEquivalence := by
    rw [show leftTensor G G.unit = Pseudofunctor.id B from G.left]
    exact inferInstanceAs (𝟭 (X ⟶ Y)).IsEquivalence
  let := Functor.isEquivalence_of_iso (translationIso G e.hom X Y)
  exact Functor.isEquivalence_of_comp_right _ (postcomp (G.tensor.obj (A,X)) (G.map e.hom (𝟙 Y)))

section Invertibility

/-- Moving one fixed factor through a product of ordinary functors. -/
theorem sectR_prod {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (a : C) (E : Type*) [Category* E] :
    CategoryTheory.Prod.sectR a E ⋙ F.prod (𝟭 E) = CategoryTheory.Prod.sectR (F.obj a) E := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro U V η
  simp
  exact F.map_id a

/-- Restricting strict associativity to a pair of fixed objects shows that
translation by their tensor product acts by the composite on hom categories. -/
theorem leftTensor_comp (A A' : B) :
    ((leftTensor G (G.tensor.obj (A',A))).mapFunctor X Y).IsEquivalence ↔
      ((leftTensor G A).mapFunctor X Y ⋙ (leftTensor G A').mapFunctor
        ((leftTensor G A).obj X) ((leftTensor G A).obj Y)).IsEquivalence := by
  let Q (P : (B × B) × B ⥤ᵖ B) : Prop :=
    (CategoryTheory.Prod.sectR (𝟙 (A',A)) (X ⟶ Y) ⋙
      P.mapFunctor ((A',A),X) ((A',A),Y)).IsEquivalence
  have h : Q (tensorLeft G.tensor) ↔ Q (tensorRight G.tensor) := iff_of_eq (congrArg Q G.assoc)
  change (((CategoryTheory.Prod.sectR (𝟙 (A',A)) (X ⟶ Y) ⋙
    (G.tensor.mapFunctor (A',A) (A',A)).prod (𝟭 (X ⟶ Y))) ⋙
      G.tensor.mapFunctor (G.tensor.obj (A',A),X) (G.tensor.obj (A',A),Y)).IsEquivalence) ↔ _ at h
  rw [sectR_prod] at h
  obtain ⟨n,_⟩ := G.cubical.normal (A',A)
  change (G.tensor.mapFunctor (A',A) (A',A)).obj (𝟙 (A',A)) = 𝟙 _ at n
  rw [n] at h
  exact h

/-- If successive pairs act by equivalences, then the first functor
is an equivalence. The middle functor is essentially surjective by
the first pair, and fully faithful by the next two. -/
theorem equivalence_of_three_pairs {C D E L R : Type*}
    [Category* C] [Category* D] [Category* E] [Category* L] [Category* R]
    (F : C ⥤ D) (H : D ⥤ E) (K : E ⥤ L) (J : L ⥤ R)
    [(F ⋙ H).IsEquivalence] [(H ⋙ K).IsEquivalence] [(K ⋙ J).IsEquivalence] :
    F.IsEquivalence := by
  let := Functor.Faithful.of_comp K J
  let : H.IsEquivalence := {
    faithful := Functor.Faithful.of_comp H K
    full := Functor.Full.of_comp_faithful H K
    essSurj := ⟨fun Z => ⟨F.obj ((F ⋙ H).objPreimage Z), ⟨(F ⋙ H).objObjPreimageIso Z⟩⟩⟩ }
  exact Functor.isEquivalence_of_comp_right F H

/-- If `A' ⊗ A ≃ I` and `A ⊗ A' ≃ I`, left translation by `A`
is a biequivalence. No adjunction or finiteness hypotheses are needed. -/
theorem leftTensor_isBiequivalence
    (e : Bicategory.Equivalence (G.tensor.obj (A',A)) G.unit)
    (d : Bicategory.Equivalence (G.tensor.obj (A,A')) G.unit) :
    IsBiequivalence (leftTensor G A) where
  onHom X Y := by
    let F := leftTensor G A
    let H := leftTensor G A'
    have h (Z W : B) := (leftTensor_comp G Z W A A').mp (leftTensor_of_equivalent_unit G Z W e)
    have t (Z W : B) := (leftTensor_comp G Z W A' A).mp (leftTensor_of_equivalent_unit G Z W d)
    let := h X Y
    let := t (F.obj X) (F.obj Y)
    let := h (H.obj (F.obj X)) (H.obj (F.obj Y))
    exact equivalence_of_three_pairs (F.mapFunctor X Y) (H.mapFunctor (F.obj X) (F.obj Y))
      (F.mapFunctor _ _) (H.mapFunctor _ _)
  onObjects Z := by
    refine ⟨(leftTensor G A').obj Z, ?_⟩
    change Nonempty (Bicategory.Equivalence (G.tensor.obj (A,G.tensor.obj (A',Z))) Z)
    rw [← G.assoc_obj]
    have t := mapEquivalence (rightTensor G Z) d
    change Bicategory.Equivalence (G.tensor.obj (G.tensor.obj (A,A'),Z))
      (G.tensor.obj (G.unit,Z)) at t
    rw [G.left_obj] at t
    exact ⟨t⟩

end Invertibility
end Gray
end CatLib.TwoCategory
