/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:53 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Basic
public import CatLib.TwoCategory.Modules.Embedding

/-! # Delooping a weak left action

The order of factors is reversed because Lean writes composition in
diagrammatic order. The source is the one-object bicategory of the
monoidal opposite. See Elgueta, *Representation theory of 2-groups on
finite dimensional 2-vector spaces*, Definition 4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.WeakAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v t
variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    (M : WeakAction k A)

/-- The functor on the sole hom category. -/
def endofunctors : Aᴹᵒᵖ ⥤ (M.toTwoVect ⟶ M.toTwoVect) where
  obj X := M.act X.unmop
  map f := ObjectProperty.homMk ((curriedAction A M.carrier).map f.unmop)
  map_id X := ObjectProperty.hom_ext _ ((curriedAction A M.carrier).map_id X.unmop)
  map_comp f g := ObjectProperty.hom_ext _ ((curriedAction A M.carrier).map_comp f.unmop g.unmop)

private theorem associativity (a b c : A) (m : M) :
    (α_ a b c).inv ⊵ₗ m =
      (αₗ a (b ⊗ c) m).hom ≫ a ⊴ₗ (αₗ b c m).hom ≫ 𝟙 _ ≫
        (αₗ a b (c ⊙ₗ m)).inv ≫ (αₗ (a ⊗ b) c m).inv := by
  apply (cancel_epi ((α_ a b c).hom ⊵ₗ m)).mp
  rw [hom_inv_actionHomLeft, associator_actionHom_assoc]
  simp

/-- A genuine pseudofunctor from the delooping of the symmetry category
to finite semisimple linear categories, including both unitor laws. -/
def deloop : Pseudofunctor (MonoidalSingleObj Aᴹᵒᵖ) (TwoVect.{u,u+1} k) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun _ => M.toTwoVect) (fun _ _ => M.endofunctors)
  mapId _ := M.actUnit
  mapComp f g := M.actMul (unmop g) (unmop f)
  map₂_whisker_left f _ _ η := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    exact funext (whiskerRight_actionHomLeft (D := M.carrier) (unmop f) η.unmop)
  map₂_whisker_right η h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    exact funext (whiskerLeft_actionHomLeft (D := M.carrier) (unmop h) η.unmop)
  map₂_associator f g h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    exact funext (M.associativity (unmop h) (unmop g) (unmop f))
  map₂_left_unitor f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    refine funext fun (m : M) => ?_
    change (ρ_ (unmop f)).hom ⊵ₗ m =
      (αₗ (unmop f) (𝟙_ A) m).hom ≫ (unmop f) ⊴ₗ (λₗ[A] m).hom ≫ 𝟙 _
    rw [rightUnitor_actionHom, Category.comp_id]
  map₂_right_unitor f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    refine funext fun (m : M) => ?_
    change (λ_ (unmop f)).hom ⊵ₗ m =
      (αₗ (𝟙_ A) (unmop f) m).hom ≫ (λₗ[A] ((unmop f) ⊙ₗ m)).hom ≫ 𝟙 _
    rw [leftUnitor_actionHom, Category.comp_id]

end CatLib.TwoCategory.Pointed.WeakAction
