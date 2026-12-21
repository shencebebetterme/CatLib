/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:28:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Triangles
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.HopfEquivalence

/-! # Change of the augmented factor of a split cross product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.OplaxMonoidal
variable {T P : Monad C} {Q Q' : Monad T.Algebra}

theorem productMap_inverse {j : Q ⟶ Q'} {k : Q' ⟶ Q} (h : j ≫ k = 𝟙 Q) :
    productMap j ≫ productMap k = 𝟙 (product T Q) := by
  ext X
  change (productMap j).app X ≫ (productMap k).app X = 𝟙 _
  rw [productMap_app,productMap_app]
  exact congrArg Monad.Algebra.Hom.f (retract_app h (T.free.obj X))

def productIso (j : Q ≅ Q') : product T Q ≅ product T Q' :=
  ⟨productMap j.hom, productMap j.inv, productMap_inverse j.hom_inv_id,
    productMap_inverse j.inv_hom_id⟩

theorem inclusion_productMap (j : Q ⟶ Q') :
    inclusion T Q ≫ productMap j = inclusion T Q' := by
  ext X
  change (inclusion T Q).app X ≫ (productMap j).app X = (inclusion T Q').app X
  rw [inclusion_app,productMap_app,inclusion_app]
  exact congrArg Monad.Algebra.Hom.f (j.app_η (T.free.obj X))

variable [MonoidalCategory C] [IsBimonad T] [IsBimonad P]

theorem IsBimonadHom.inv {i : T ≅ P} (h : IsBimonadHom i.hom) : IsBimonadHom i.inv := by
  let j := (monadToFunctor C).mapIso i
  have e (X Y : C) : j.hom.app (X ⊗ Y) ≫ δ P.toFunctor X Y =
      δ T.toFunctor X Y ≫ (j.hom.app X ⊗ₘ j.hom.app Y) := h.tensor X Y
  constructor
  · change j.inv.app _ ≫ _ = _
    rw [← h.unit]
    exact (j.inv_hom_id_app_assoc _ _)
  · intro X Y
    change j.inv.app _ ≫ _ = _ ≫ (j.inv.app X ⊗ₘ j.inv.app Y)
    apply (cancel_epi (j.hom.app (X ⊗ Y))).mp
    erw [Iso.hom_inv_id_app_assoc,← assoc,e,assoc,tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app,Iso.hom_inv_id_app,id_tensorHom_id,comp_id]

variable {A B : Augmented T.Algebra}

theorem productMap_projection (j : A ⟶ B) :
    productMap j.f ≫ projection B.a = projection A.a := by
  ext X
  change (productMap j.f).app X ≫ (projection B.a).app X = (projection A.a).app X
  rw [projection_app,productMap_app,projection_app]
  exact congrArg Monad.Algebra.Hom.f (j.augment (T.free.obj X))

def augmentedIso (j : A ≅ B) : product T A.T ≅ product T B.T :=
  productIso ⟨j.hom.f,j.inv.f,congrArg Augmented.Hom.f j.hom_inv_id,
    congrArg Augmented.Hom.f j.inv_hom_id⟩

theorem augmentedIso_bimonad (j : A ≅ B) : IsBimonadHom (augmentedIso j).hom :=
  productMap_bimonad j.hom.f ⟨j.hom.counit,j.hom.tensor⟩

end CatLib.Bimonad.Cross
