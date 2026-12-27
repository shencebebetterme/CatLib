/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:57:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularBimoduleCenter
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor

/-! # The interchange of regular bimodule endofunctors

On a product, move the two endofunctors to opposite factors. The two
orders of composition have the same separated target. This determines
a crossing and characterizes the braiding under the equivalence with the
Drinfeld center.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable (A B : BimoduleFunctor C C C C)

def separate (X Y : C) :
    (B.comp A).toFunctor.obj (X ⊗ Y) ⟶ B.toFunctor.obj X ⊗ A.toFunctor.obj Y :=
  A.toFunctor.map (δₗ B.toFunctor (mop Y) X) ≫ δₗ A.toFunctor (B.toFunctor.obj X) Y

def separate' (X Y : C) :
    (A.comp B).toFunctor.obj (X ⊗ Y) ⟶ B.toFunctor.obj X ⊗ A.toFunctor.obj Y :=
  B.toFunctor.map (δₗ A.toFunctor X Y) ≫ δₗ B.toFunctor (mop (A.toFunctor.obj Y)) X

instance (X Y : C) : IsIso (separate' A B X Y) := by unfold separate'; infer_instance

/-- The endofunctors may be interchanged over any two factors. -/
def Interchanges (f : B.comp A ⟶ A.comp B) : Prop :=
  ∀ X Y, f.hom.app (X ⊗ Y) ≫ separate' A B X Y = separate A B X Y

variable {A B} {A' B' : BimoduleFunctor C C C C}

theorem Interchanges.unique {f g : B.comp A ⟶ A.comp B}
    (h : Interchanges A B f) (u : Interchanges A B g) : f = g := by
  apply Hom.ext
  apply NatTrans.ext
  funext X
  apply (cancel_mono ((A.comp B).toFunctor.map (ρ_ X).inv)).mp
  rw [← f.hom.naturality,← g.hom.naturality]
  exact congrArg (_ ≫ ·) ((cancel_mono (separate' A B X (𝟙_ C))).mp ((h _ _).trans (u _ _).symm))

theorem separate_natural (a : A ⟶ A') (b : B ⟶ B') (X Y : C) :
    (b ⊗ₘ a).hom.app (X ⊗ Y) ≫ separate A' B' X Y =
      separate A B X Y ≫ (b.hom.app X ⊗ₘ a.hom.app Y) := by
  change (A.toFunctor.map (b.hom.app (X ⊗ Y)) ≫ a.hom.app _) ≫ _ = _
  simp only [separate,Category.assoc]
  erw [← a.hom.naturality_assoc,← A.toFunctor.map_comp_assoc,← b.asRight.comm_colineator,
    A.toFunctor.map_comp,Category.assoc,← a.asLeft.comm_colineator,
    δₗ_naturality_left_assoc A.toFunctor (b.hom.app X) Y,tensorHom_def]
  rfl

theorem separate'_natural (a : A ⟶ A') (b : B ⟶ B') (X Y : C) :
    (a ⊗ₘ b).hom.app (X ⊗ Y) ≫ separate' A' B' X Y =
      separate' A B X Y ≫ (b.hom.app X ⊗ₘ a.hom.app Y) := by
  change (B.toFunctor.map (a.hom.app (X ⊗ Y)) ≫ b.hom.app _) ≫ _ = _
  simp only [separate',Category.assoc]
  erw [← b.hom.naturality_assoc,← B.toFunctor.map_comp_assoc,← a.asLeft.comm_colineator,
    B.toFunctor.map_comp,Category.assoc,← b.asRight.comm_colineator,
    δₗ_naturality_left_assoc B.toFunctor (a.hom.app Y).mop X,tensorHom_def']
  rfl

theorem Interchanges.of_iso {f : B.comp A ⟶ A.comp B} {g : B'.comp A' ⟶ A'.comp B'}
    (h : Interchanges A B f) (a : A ≅ A') (b : B ≅ B')
    (e : (b.hom ⊗ₘ a.hom) ≫ g = f ≫ (a.hom ⊗ₘ b.hom)) :
    Interchanges A' B' g := by
  intro X Y
  let i := b ⊗ᵢ a
  apply (cancel_epi (((forget.mapIso i).app (X ⊗ Y)).hom)).mp
  have q := congrArg (fun t : B.comp A ⟶ A'.comp B' => t.hom.app (X ⊗ Y)) e
  change (b.hom ⊗ₘ a.hom).hom.app _ ≫ _ = f.hom.app _ ≫ _ at q
  change (b.hom ⊗ₘ a.hom).hom.app _ ≫ _ = (b.hom ⊗ₘ a.hom).hom.app _ ≫ _
  rw [← Category.assoc,q,Category.assoc,separate'_natural,separate_natural,← Category.assoc,h]

end CatLib.BimoduleFunctor
