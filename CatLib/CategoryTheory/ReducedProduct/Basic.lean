/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:34 +08:00
-/
module

public import CatLib.CategoryTheory.ReducedProduct.Germ
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Reduced products of linear categories

Objects are families of objects. Morphisms are germs of families of
morphisms along the given filter. Keeping the objects unquotiented
avoids transports in the monoidal constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe v u w
open Filter
variable {ι : Type*}

/-- A category of families with eventual equality on morphisms. -/
structure ReducedProduct (U : Filter ι) (C : ι → Type*) where
  obj : ∀ i, C i

namespace ReducedProduct

variable {U : Filter ι} {C : ι → Type u} [∀ i, Category.{v} (C i)]
    {X Y Z : ReducedProduct U C}

theorem DepGerm.congr {T : ι → Type*} {x y : ∀ i, T i} (h : ∀ i, x i = y i) :
    DepGerm.mk U x = DepGerm.mk U y := congrArg (DepGerm.mk U) (funext h)

instance category : Category (ReducedProduct U C) where
  Hom X Y := DepGerm U (fun i => X.obj i ⟶ Y.obj i)
  id X := DepGerm.mk U (fun i => 𝟙 (X.obj i))
  comp := DepGerm.map₂ (fun _ => (· ≫ ·))
  id_comp := by
    intro X Y f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun _ => Category.id_comp _
  comp_id := by
    intro X Y f
    induction f using DepGerm.induction with | _ f
    exact DepGerm.congr fun _ => Category.comp_id _
  assoc := by
    intro W X Y Z f g h
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    induction h using DepGerm.induction with | _ h
    exact DepGerm.congr fun _ => Category.assoc _ _ _

/-- A family of morphisms gives a morphism in the reduced product. -/
def hom (f : ∀ i, X.obj i ⟶ Y.obj i) : X ⟶ Y := DepGerm.mk U f

theorem hom_eq {f g : ∀ i, X.obj i ⟶ Y.obj i} :
    hom (X := X) (Y := Y) f = hom g ↔ ∀ᶠ i in U, f i = g i :=
  DepGerm.mk_eq

/-- Pointwise isomorphisms always give an isomorphism. -/
def iso (e : ∀ i, X.obj i ≅ Y.obj i) : X ≅ Y where
  hom := hom fun i => (e i).hom
  inv := hom fun i => (e i).inv
  hom_inv_id := DepGerm.congr fun i => (e i).hom_inv_id
  inv_hom_id := DepGerm.congr fun i => (e i).inv_hom_id

variable [∀ i, Preadditive (C i)]

instance preadditive : Preadditive (ReducedProduct U C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (DepGerm U (fun i => X.obj i ⟶ Y.obj i)))
  add_comp := by
    intro X Y Z f g h
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    induction h using DepGerm.induction with | _ h
    exact DepGerm.congr fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add := by
    intro X Y Z f g h
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    induction h using DepGerm.induction with | _ h
    exact DepGerm.congr fun _ => Preadditive.comp_add _ _ _ _ _ _

theorem sum_hom {J : Type*} (s : Finset J) (f : J → ∀ i, X.obj i ⟶ Y.obj i) :
    ∑ j ∈ s, hom (X := X) (Y := Y) (f j) = hom (fun i => ∑ j ∈ s, f j i) :=
  DepGerm.sum_mk s f

variable (k : Type*) [Semiring k] [∀ i, Linear k (C i)]

instance linear : Linear k (ReducedProduct U C) where
  homModule X Y := inferInstanceAs (Module k (DepGerm U (fun i => X.obj i ⟶ Y.obj i)))
  smul_comp := by
    intro X Y Z r f g
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    exact DepGerm.congr fun _ => Linear.smul_comp _ _ _ r _ _
  comp_smul := by
    intro X Y Z f r g
    induction f using DepGerm.induction with | _ f
    induction g using DepGerm.induction with | _ g
    exact DepGerm.congr fun _ => Linear.comp_smul _ _ _ _ r _

end ReducedProduct
end CatLib
