/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:20:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.LeftActionFunctor
public import CatLib.TensorCategory.Module.RelativeDeligne

/-! # The balanced action on modules over an algebra

For a right regular presentation `{}_A C` and any left `C`-module `N`,
the exterior bifunctor to `{}_A N` sends `(L,n)` to `L · n` with action
`A · (L · n) → (A ⊗ L) · n → L · n`. Its balancing is the action associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C] [MonoidalLeftAction C N]
  (A : C) [MonObj A]
local notation "LMod" => LeftActionModules C A
attribute [local instance] rightAction

/-- The bifunctor `(L,n) ↦ L · n`, carrying the resulting left `A`-action. -/
def exterior : LMod × N ⥤ LeftActionModules N A :=
  Functor.uncurry.obj (ModuleFunctor.regularAction C N ⋙ map A).flip

theorem exterior_map {L L' : LMod} {n n' : N} (f : L ⟶ L') (g : n ⟶ n') :
    ((exterior A).map (f ×ₘ g)).f = f.f ⊙ₗₘ g := (actionHom_def f.f g).symm

theorem rightAssoc_carrier (L : LMod) (X Y : C) :
    (αᵣ L X Y).hom.f = (α_ L.A X Y).inv := by
  change (α_ L.A X Y).inv ≫ 𝟙 _ = _
  simp

private theorem rightUnit_carrier (L : LMod) : (ρᵣ[C] L).hom.f = (ρ_ L.A).hom := by
  change (ρ_ L.A).hom ≫ 𝟙 _ = _
  simp

/-- The action associator is `A`-linear, so it balances the exterior bifunctor. -/
def exteriorBalance (L : LMod) (X : C) (n : N) :
    (exterior A).obj (L ⊙ᵣ X,n) ≅ (exterior A).obj (L,X ⊙ₗ n) :=
  Monad.Algebra.isoMk (by exact αₗ L.A X n) (by
    change A ⊴ₗ (αₗ L.A X n).hom ≫ (αₗ A L.A (X ⊙ₗ n)).inv ≫ L.a ⊵ₗ (X ⊙ₗ n) =
      ((αₗ A (L.A ⊗ X) n).inv ≫ ((α_ A L.A X).inv ≫ L.a ▷ X) ⊵ₗ n) ≫ (αₗ L.A X n).hom
    have pent := associator_actionHom A L.A X n
    have nat := whiskerRight_actionHomLeft X L.a n
    rw [comp_actionHomLeft, Category.assoc, Category.assoc, nat, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi (αₗ A (L.A ⊗ X) n).hom).mp
    apply (cancel_epi ((α_ A L.A X).hom ⊵ₗ n)).mp
    simp only [← Category.assoc]
    simp only [Category.assoc, reassoc_of% pent, Iso.hom_inv_id_assoc, hom_inv_actionHomLeft_assoc]
    rfl)

/-- The lift of `(L,n) ↦ L · n` to a balanced bifunctor. The associator
pentagon and triangle give its two balancing diagrams. -/
def balancedExterior : BalancedBifunctor C LMod N (LeftActionModules N A) where
  toFunctor := exterior A
  balance := exteriorBalance A
  naturality := by
    intro L L' X X' n n' f g h
    apply Monad.Algebra.Hom.ext
    change ((exterior A).map ((f ⊙ᵣₘ g) ×ₘ h)).f ≫ (αₗ L'.A X' n').hom =
      (αₗ L.A X n).hom ≫ ((exterior A).map (f ×ₘ (g ⊙ₗₘ h))).f
    rw [exterior_map, exterior_map]
    change (((f.f ▷ _) ≫ _ ◁ g) ⊙ₗₘ h) ≫ _ = _
    rw [← tensorHom_def]
    exact actionAssocIso_hom_naturality f.f g h
  associativity L X Y n := by
    apply Monad.Algebra.Hom.ext
    change ((exterior A).map ((αᵣ L X Y).hom ×ₘ 𝟙 n)).f ≫ (αₗ (L.A ⊗ X) Y n).hom ≫ (αₗ L.A X (Y ⊙ₗ n)).hom =
      (αₗ L.A (X ⊗ Y) n).hom ≫ ((exterior A).map (𝟙 L ×ₘ (αₗ X Y n).hom)).f
    rw [exterior_map, exterior_map, rightAssoc_carrier, actionHom_id]
    change _ = _ ≫ (𝟙 L.A ⊙ₗₘ _)
    rw [id_actionHom]
    apply (cancel_epi ((α_ L.A X Y).hom ⊵ₗ n)).mp
    rw [hom_inv_actionHomLeft_assoc, associator_actionHom]
  unit L n := by
    apply Monad.Algebra.Hom.ext
    change (αₗ L.A (𝟙_ C) n).hom ≫ ((exterior A).map (𝟙 L ×ₘ (λₗ[C] n).hom)).f =
      ((exterior A).map ((ρᵣ[C] L).hom ×ₘ 𝟙 n)).f
    rw [exterior_map, exterior_map, rightUnit_carrier, actionHom_id]
    change _ ≫ (𝟙 L.A ⊙ₗₘ _) = _
    rw [id_actionHom, rightUnitor_actionHom]


open MonObj
/-- The regular left module is `(A,μ)`. -/
def regular : LMod := letI := ModObj.regular A; ofAction A

/-- The exterior product of the regular module and `n` is the free module `A · n`. -/
def regularExteriorIso (n : N) :
    (exterior A).obj (regular A,n) ≅ (leftActionMonad N A).free.obj n := Iso.refl _

/-- The algebra action gives the counit `{}_A A · L → L`, with carrier `a_L`. -/
def actionMap (L : LMod) : regular A ⊙ᵣ L.A ⟶ L where
  f := L.a
  h := L.assoc.symm

@[reassoc] theorem actionMap_naturality {L L' : LMod} (f : L ⟶ L') :
    (regular A ⊴ᵣ f.f) ≫ actionMap A L' = actionMap A L ≫ f :=
  Monad.Algebra.Hom.ext f.h

@[reassoc] theorem actionMap_tensor (L : LMod) (x : C) :
    actionMap A (L ⊙ᵣ x) = (αᵣ (regular A) L.A x).hom ≫ (actionMap A L ⊵ᵣ x) := by
  apply Monad.Algebra.Hom.ext
  change (α_ A L.A x).inv ≫ L.a ▷ x = (αᵣ (regular A) L.A x).hom.f ≫ L.a ▷ x
  rw [rightAssoc_carrier]
  rfl

end CatLib.LeftActionModules
