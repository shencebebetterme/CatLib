/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:21:33 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Lift
public import CatLib.TensorCategory.DavydovYetter.Complex
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Transport of central coefficients along a tensor functor
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] {R : D ⥤ C} (a : F ⊣ R)

open RelativeCenter

/-- Applying the tensor functor to a central object and its half-braiding. -/
def centralPush (F : C ⥤ D) [F.Monoidal] : RelativeCenter (𝟭 C) ⥤ RelativeCenter F :=
  (equivIdentity C).inverse ⋙ push F

/-- The half-braiding on the right adjoint is characterized by the projection formula. -/
def centralLift : RelativeCenter F ⥤ RelativeCenter (𝟭 C) :=
  (liftRight a).1 ⋙ (equivIdentity C).functor

/-- The adjunction on relative centers. -/
def pushAdjunction : centralPush F ⊣ centralLift a :=
  (equivIdentity C).symm.toAdjunction.comp (liftRight a).2

theorem liftRight_hom (A : Center C) (B : RelativeCenter F) (f : (push F).obj A ⟶ B) :
    ((liftRight a).2.homEquiv A B f).f = a.homEquiv A.1 B.1 f.f := by
  have e (g : A ⟶ (liftRight a).1.obj B) :
      (((liftRight a).2.homEquiv A B).symm g).f = (a.homEquiv A.1 B.1).symm g.f := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    change F.map g.f ≫ ((liftRight a).2.counit.app B).f = _
    rw [liftRight_counit]
  apply (a.homEquiv A.1 B.1).symm.injective
  rw [← e, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem pushAdjunction_apply {A : RelativeCenter (𝟭 C)} {B : RelativeCenter F}
    (f : (centralPush F).obj A ⟶ B) :
    ((pushAdjunction a).homEquiv A B f).f = a.homEquiv _ _ f.f := by
  unfold pushAdjunction
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit]
  change 𝟙 _ ≫ ((liftRight a).2.homEquiv _ _ f).f = _
  rw [id_comp]
  exact liftRight_hom a _ _ f

theorem pushAdjunction_symm {A : RelativeCenter (𝟭 C)} {B : RelativeCenter F}
    (f : A ⟶ (centralLift a).obj B) :
    ((pushAdjunction a).homEquiv A B |>.symm f).f = (a.homEquiv _ _).symm f.f := by
  apply (a.homEquiv A.1 B.1).injective
  erw [← pushAdjunction_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Transport preserves the trivial coefficient. -/
def pushUnit (F : C ⥤ D) [F.Monoidal] :
    (centralPush F).obj (𝟙_ (RelativeCenter (𝟭 C))) ≅ 𝟙_ (RelativeCenter F) :=
  (Functor.Monoidal.εIso (push F)).symm

section Linear

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [F.Additive]

instance : (centralPush F).Additive where
  map_add {_ _ f g} := RelativeCenter.Hom.ext (F.map_add (f := f.f) (g := g.f))

instance (k : Type*) [CommRing k] [Linear k C] [Linear k D]
    [MonoidalLinear k C] [MonoidalLinear k D] [F.Linear k] : (centralPush F).Linear k where
  map_smul f r := RelativeCenter.Hom.ext (F.map_smul r f.f)

end Linear

end CatLib.DavydovYetter.Bar
