/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:40:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Full

/-! # Regular augmentations and lax central bialgebras

The comparison at X is the left regularity map T(X) → T(𝟙) ⊗ X.
Its compatibility with multiplication, unit, comultiplication and
augmentation identifies the essential image of realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace Augmented
variable (A : Augmented C) (h : regular C A)

def reg : Regular A.T := ⟨A.a,h⟩

def central : CentralBialg C where
  X := A.T.obj (𝟙_ C)
  mon := (A.reg h).mon
  comon := Regular.comon A.T
  data := (A.reg h).reconstruct

def monadIso : A.T ≅ (A.central h).realize.T :=
  MonadIso.mk (A.reg h).normalForm (A.a.u_unit) (fun X => by
    change A.T.μ.app X ≫ (A.a.u X).f =
      (A.T.map (A.a.u X).f ≫ (A.a.u (A.T.obj (𝟙_ C) ⊗ X)).f) ≫
        (α_ _ _ X).inv ≫ (A.reg h).m ▷ X
    have t := (A.reg h).u_natural (A.a.u X).f
    erw [t,assoc]
    exact (A.reg h).u_mul X)

def comparison : A ≅ (A.central h).realize :=
  isoMk (A.monadIso h) ((A.reg h).u_augmentation) (fun X Y => ((A.reg h).u_tensor X Y).symm)

theorem comparison_app (X : C) : (A.comparison h).hom.f.app X = (A.a.u X).f := rfl

end Augmented

namespace CentralBialg

theorem image_iff (A : Augmented C) :
    (realization C).essImage A ↔ Augmented.regular C A := by
  constructor
  · rintro ⟨B,⟨e⟩⟩ X
    let j := (monadToFunctor C).mapIso (show B.realize.T ≅ A.T from
      ⟨e.hom.f,e.inv.f,congrArg Augmented.Hom.f e.hom_inv_id,congrArg Augmented.Hom.f e.inv_hom_id⟩)
    have h : IsIso (B.realize.a.u X) := B.regular X
    have : IsIso (B.realize.a.u X).f := B.realize.T.forget.map_isIso (B.realize.a.u X)
    have t : j.hom.app X ≫ (A.a.u X).f = (B.realize.a.u X).f ≫ j.hom.app (𝟙_ C) ▷ X :=
      Augmented.Hom.u e.hom X
    have : IsIso (j.hom.app X ≫ (A.a.u X).f) := by rw [t]; infer_instance
    have := (isIso_comp_left_iff (j.hom.app X) (A.a.u X).f).mp this
    exact A.T.algebra_iso_of_iso _
  · intro h
    exact ⟨A.central h,⟨(A.comparison h).symm⟩⟩

variable (C)

abbrev toRegular : CentralBialg C ⥤ (Augmented.regular C).FullSubcategory :=
  (Augmented.regular C).lift (realization C) regular

instance : (toRegular C).EssSurj where
  mem_essImage A := ⟨A.obj.central A.property,⟨ObjectProperty.isoMk _ (A.obj.comparison A.property).symm⟩⟩

instance : (toRegular C).IsEquivalence where

/-- Theorem 5.17 of Bruguières, Lack and Virelizier. -/
def equivalence : CentralBialg C ≌ (Augmented.regular C).FullSubcategory :=
  (toRegular C).asEquivalence

end CentralBialg
end CatLib.Bimonad
