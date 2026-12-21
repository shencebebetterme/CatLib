/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:36:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Counit
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Categories of lax central bialgebras and augmented bimonads -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Functor.OplaxMonoidal

structure CentralBialg (C : Type*) [Category* C] [MonoidalCategory C] where
  X : C
  [mon : MonObj X]
  [comon : ComonObj X]
  data : LaxCentralBialgebra X

attribute [instance] CentralBialg.mon CentralBialg.comon

namespace CentralBialg

@[ext] structure Hom (A B : CentralBialg C) where
  f : A.X ⟶ B.X
  [mon : IsMonHom f]
  [comon : IsComonHom f]
  slide (X : C) : f ▷ X ≫ B.data.s X = A.data.s X ≫ X ◁ f

attribute [instance] Hom.mon Hom.comon

instance : Category (CentralBialg C) where
  Hom := Hom
  id A := { f := 𝟙 A.X, slide := fun X => by simp }
  comp f g := {
    f := f.f ≫ g.f
    slide := fun X => by
      rw [comp_whiskerRight,assoc,g.slide,← assoc,f.slide,assoc,whiskerLeft_comp] }
  id_comp f := Hom.ext (id_comp _)
  comp_id f := Hom.ext (comp_id _)
  assoc f g h := Hom.ext (assoc ..)

end CentralBialg

structure Augmented (C : Type*) [Category* C] [MonoidalCategory C] where
  T : Monad C
  [bim : IsBimonad T]
  a : Augmentation T

attribute [instance] Augmented.bim

namespace Augmented

/-- Preservation of the oplax unit follows from preservation of the augmentation. -/
@[ext] structure Hom (A B : Augmented C) where
  f : A.T ⟶ B.T
  augment (X : C) : f.app X ≫ B.a.e.app X = A.a.e.app X
  tensor (X Y : C) : f.app (X ⊗ Y) ≫ δ B.T.toFunctor X Y =
    δ A.T.toFunctor X Y ≫ (f.app X ⊗ₘ f.app Y)

attribute [reassoc] Hom.augment Hom.tensor

instance : Category (Augmented C) where
  Hom := Hom
  id A := {
    f := 𝟙 A.T
    augment X := id_comp _
    tensor X Y := by
      change 𝟙 _ ≫ _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp }
  comp {A B D} f g := {
    f := f.f ≫ g.f
    augment X := (assoc ..).trans (by rw [g.augment,f.augment])
    tensor X Y := by
      change (f.f.app _ ≫ g.f.app _) ≫ δ D.T.toFunctor X Y =
        δ A.T.toFunctor X Y ≫ ((f.f.app X ≫ g.f.app X) ⊗ₘ (f.f.app Y ≫ g.f.app Y))
      rw [assoc,g.tensor,f.tensor_assoc,tensorHom_comp_tensorHom] }
  id_comp f := Hom.ext (id_comp _)
  comp_id f := Hom.ext (comp_id _)
  assoc f g h := Hom.ext (assoc ..)

variable {A B : Augmented C}

theorem Hom.counit (f : A ⟶ B) :
    f.f.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η B.T.toFunctor =
      Functor.OplaxMonoidal.η A.T.toFunctor := by
  rw [← A.a.one,← B.a.one,f.augment]

def isoMk (i : A.T ≅ B.T) (e : ∀ X, i.hom.app X ≫ B.a.e.app X = A.a.e.app X)
    (t : ∀ X Y, i.hom.app (X ⊗ Y) ≫ δ B.T.toFunctor X Y =
      δ A.T.toFunctor X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y)) : A ≅ B where
  hom := ⟨i.hom,e,t⟩
  inv := {
    f := i.inv
    augment X := by
      rw [← e,← assoc]
      have w := NatTrans.congr_app (congrArg MonadHom.toNatTrans i.inv_hom_id) X
      exact (congrArg (· ≫ B.a.e.app X) w).trans (id_comp _)
    tensor X Y := by
      let j := (monadToFunctor C).mapIso i
      change j.inv.app _ ≫ _ = _ ≫ (j.inv.app X ⊗ₘ j.inv.app Y)
      apply (cancel_epi (j.hom.app (X ⊗ Y))).mp
      rw [Iso.hom_inv_id_app_assoc]
      have h : j.hom.app (X ⊗ Y) ≫ δ B.T.toFunctor X Y =
          δ A.T.toFunctor X Y ≫ (j.hom.app X ⊗ₘ j.hom.app Y) := t X Y
      rw [← assoc,h,assoc,tensorHom_comp_tensorHom,Iso.hom_inv_id_app,Iso.hom_inv_id_app]
      erw [id_tensorHom,whiskerLeft_id,comp_id] }
  hom_inv_id := Hom.ext i.hom_inv_id
  inv_hom_id := Hom.ext i.inv_hom_id

def regular (C : Type*) [Category* C] [MonoidalCategory C] : ObjectProperty (Augmented C) :=
  fun A => ∀ X, IsIso (A.a.u X)

end Augmented
end CatLib.Bimonad
