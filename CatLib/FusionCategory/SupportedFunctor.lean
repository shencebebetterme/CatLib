/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:59:05 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjection
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Functoriality of supported subobjects

A choice of maximal supported subobjects is a right adjoint to the
inclusion. Its composite with inclusion acts by restriction of
morphisms. No semisimplicity or closure under tensor product is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.SupportedPart
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] {P : ObjectProperty C}
    (p : ∀ X, SupportedPart P X)

/-- The endofunctor projecting to the given support. -/
def projection : C ⥤ C where
  obj X := (p X).obj
  map {X Y} f := (p Y).lift (p X).supported ((p X).ι ≫ f)
  map_id X := (cancel_mono (p X).ι).mp (by simp)
  map_comp {X Y Z} f g := (cancel_mono (p Z).ι).mp (by simp)

@[reassoc (attr := simp)]
theorem projection_map_ι {X Y : C} (f : X ⟶ Y) :
    (projection p).map f ≫ (p Y).ι = (p X).ι ≫ f := (p Y).lift_ι (p X).supported _

/-- The universal inclusions are natural in the ambient object. -/
def inclusion : projection p ⟶ 𝟭 C where
  app X := (p X).ι
  naturality _ _ f := projection_map_ι p f

instance : Mono (inclusion p) := by
  let (X : C) : Mono ((inclusion p).app X) := (p X).mono
  exact NatTrans.mono_of_mono_app (inclusion p)

instance [Preadditive C] : (projection p).Additive where
  map_add {X Y} f g := (cancel_mono (p Y).ι).mp (by simp)

instance (k : Type*) [Semiring k] [Preadditive C] [Linear k C] :
    (projection p).Linear k where
  map_smul {X Y} f a := (cancel_mono (p Y).ι).mp (by simp)

instance : (projection p).PreservesMonomorphisms where
  preserves f _ := mono_of_mono_fac (projection_map_ι p f)

/-- Retain the proof of support on each value. -/
def coreflector : C ⥤ P.FullSubcategory :=
  P.lift (projection p) (fun X => (p X).supported)

/-- Maps from a supported object correspond to maps into the supported part. -/
def homEquiv (X : P.FullSubcategory) (Y : C) :
    (P.ι.obj X ⟶ Y) ≃ (X ⟶ (coreflector p).obj Y) where
  toFun f := P.homMk ((p Y).lift X.property f)
  invFun f := f.hom ≫ (p Y).ι
  left_inv f := (p Y).lift_ι X.property f
  right_inv f := by
    apply P.fullyFaithfulι.map_injective
    exact (cancel_mono (p Y).ι).mp ((p Y).lift_ι X.property (f.hom ≫ (p Y).ι))

def adjunction : P.ι ⊣ coreflector p :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv p
    homEquiv_naturality_left_symm := fun f g => Category.assoc f.hom g.hom _
    homEquiv_naturality_right := by
      intro X Y Z f g
      apply P.fullyFaithfulι.map_injective
      apply (cancel_mono (p Z).ι).mp
      change (p Z).lift X.property (f ≫ g) ≫ (p Z).ι =
        ((p Y).lift X.property f ≫ (projection p).map g) ≫ (p Z).ι
      rw [lift_ι,Category.assoc,projection_map_ι,← Category.assoc,lift_ι]
  }

end CatLib.SupportedPart
