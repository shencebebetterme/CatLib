/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:54 +08:00
-/
module

public import CatLib.TwoCategory.BiequivalenceCancellation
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

/-- Whether translation is a biequivalence depends only on the equivalence class of the object. -/
theorem leftTensor_isBiequivalence_iff (e : Bicategory.Equivalence A A') :
    IsBiequivalence (leftTensor G A) ↔ IsBiequivalence (leftTensor G A') :=
  IsBiequivalence.iff_of_comparisons
    (fun x => G.map e.hom (𝟙 x))
    (fun x => (mapEquivalence (rightTensor G x) e).isEquivalence)
    (fun x y => (translationIso G e.hom x y).symm)

/-- Translation by an object equivalent to the unit is a biequivalence. -/
theorem leftTensor_biequivalence_of_unit (e : Bicategory.Equivalence A G.unit) :
    IsBiequivalence (leftTensor G A) := by
  rw [leftTensor_isBiequivalence_iff G e, show leftTensor G G.unit = Pseudofunctor.id B from G.left]
  exact identity_isBiequivalence B

/-- Translation by an object equivalent to the unit induces local equivalences. -/
theorem leftTensor_of_equivalent_unit (e : Bicategory.Equivalence A G.unit) :
    ((leftTensor G A).mapFunctor X Y).IsEquivalence :=
  (leftTensor_biequivalence_of_unit G e).onHom X Y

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

/-- Translation by a tensor product is a biequivalence exactly when the
composite of the two translations is a biequivalence. -/
theorem leftTensor_comp_iff (A A' : B) :
    IsBiequivalence (leftTensor G (G.tensor.obj (A',A))) ↔
      IsBiequivalence ((leftTensor G A).comp (leftTensor G A')) := by
  rw [IsBiequivalence.criterion, IsBiequivalence.criterion]
  refine and_congr (forall₂_congr fun X Y => leftTensor_comp G X Y A A')
    (forall_congr' fun Y => exists_congr fun X => ?_)
  change (∃ e : G.tensor.obj (G.tensor.obj (A',A),X) ⟶ Y, Bicategory.IsEquivalence e) ↔
    (∃ e : G.tensor.obj (A',G.tensor.obj (A,X)) ⟶ Y, Bicategory.IsEquivalence e)
  rw [G.assoc_obj]

/-- Of three adjacent pairs of equivalences only the first two are needed. -/
theorem equivalence_of_three_pairs {C D E L R : Type*}
    [Category* C] [Category* D] [Category* E] [Category* L] [Category* R]
    (F : C ⥤ D) (H : D ⥤ E) (K : E ⥤ L) (J : L ⥤ R)
    [(F ⋙ H).IsEquivalence] [(H ⋙ K).IsEquivalence] [(K ⋙ J).IsEquivalence] :
    F.IsEquivalence :=
  Functor.isEquivalence_first F H K

/-- If `A' ⊗ A ≃ I` and `A ⊗ A' ≃ I`, left translation by `A`
is a biequivalence. No adjunction or finiteness hypotheses are needed. -/
theorem leftTensor_isBiequivalence
    (e : Bicategory.Equivalence (G.tensor.obj (A',A)) G.unit)
    (d : Bicategory.Equivalence (G.tensor.obj (A,A')) G.unit) :
    IsBiequivalence (leftTensor G A) := by
  have h := (leftTensor_comp_iff G A A').mp (leftTensor_biequivalence_of_unit G e)
  have k := (leftTensor_comp_iff G A' A).mp (leftTensor_biequivalence_of_unit G d)
  exact h.first k

end Invertibility
end Gray
end CatLib.TwoCategory
