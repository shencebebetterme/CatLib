/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:09:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Reassociate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cosimplicial endomorphisms and automorphisms of ordinary tensor powers

Both identifications are induced by evaluation on the tensor diagrams of
tuples and conjugation by the comparison of bracketings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{w} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

open SimplexCategory
variable (n : ℕ)

/-- Automorphisms on interval diagrams are automorphisms of the tensor power. -/
def autPower : Automorphisms F n ≃* Aut (power F n) :=
  (((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    ((CategoryTheory.Functor.whiskeringLeft _ _ D).obj (tuples C n).functor))).autMulEquivOfFullyFaithful
      (total F (Fin (n+1)))).trans (Aut.autMulEquivOfIso (powerIso F n).symm)

theorem autPower_app (t : Automorphisms F n) (X : Fin n → C) :
    (autPower F n t).asIso.hom.app X =
      (powerIso F n).hom.app X ≫ t.asIso.hom.app ((tuples C n).functor.obj X) ≫
        (powerIso F n).inv.app X := rfl

/-- The cosimplicial group on left-associated powers. -/
def powerGroup : CosimplicialObject GrpCat.{max u w} where
  obj I := GrpCat.of (Aut (power F I.len))
  map {I J} f := GrpCat.ofHom ((autPower F J.len).toMonoidHom.comp
    ((actAut f).comp (autPower F I.len).symm.toMonoidHom))
  map_id I := GrpCat.hom_ext (MonoidHom.ext fun a => by
    have h : actAut (𝟙 I) = MonoidHom.id (Automorphisms F I.len) :=
      congrArg GrpCat.Hom.hom ((automorphisms F).map_id I)
    change autPower F I.len (actAut (𝟙 I) ((autPower F I.len).symm a)) = a
    rw [h]
    exact MulEquiv.apply_symm_apply _ _)
  map_comp {I J K} f g := GrpCat.hom_ext (MonoidHom.ext fun a => by
    have h : actAut (f ≫ g) = (actAut g (F := F)).comp (actAut f) :=
      congrArg GrpCat.Hom.hom ((automorphisms F).map_comp f g)
    change autPower F K.len (actAut (f ≫ g) ((autPower F I.len).symm a)) =
      autPower F K.len (actAut g ((autPower F J.len).symm
        (autPower F J.len (actAut f ((autPower F I.len).symm a)))))
    rw [h, MulEquiv.symm_apply_apply]
    rfl)

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]

/-- Endomorphism algebras in tuple coordinates. -/
def endPower : Cochains F (Fin (n+1)) ≃ₐ[R] End (power F n) :=
  (endAlgEquivOfPrecomp R (tuples C n) (total F (Fin (n+1)))).trans
    (endAlgEquivOfIso R (powerIso F n).symm)

theorem endPower_app (t : Cochains F (Fin (n+1))) (X : Fin n → C) :
    (endPower F n R t).asHom.app X =
      (powerIso F n).hom.app X ≫ t.asHom.app ((tuples C n).functor.obj X) ≫
        (powerIso F n).inv.app X := rfl

/-- The group comparison is induced on units by the algebra comparison. -/
theorem autPower_toEnd (t : Automorphisms F n) :
    (autPower F n t).toEnd = endPower F n R t.toEnd := rfl

variable [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The cosimplicial algebra on left-associated powers. -/
def powerAlgebra : CosimplicialObject (AlgCat.{max u w} R) where
  obj I := AlgCat.of R (End (power F I.len))
  map {I J} f := AlgCat.ofHom ((endPower F J.len R).toAlgHom.comp
    ((actAlg R f.toOrderHom).comp (endPower F I.len R).symm.toAlgHom))
  map_id I := AlgCat.hom_ext _ (AlgHom.ext fun a => by
    change endPower F I.len R (act OrderHom.id ((endPower F I.len R).symm a)) = a
    rw [act_id, AlgEquiv.apply_symm_apply])
  map_comp {I J K} f g := AlgCat.hom_ext _ (AlgHom.ext fun a => by
    change endPower F K.len R (act (g.toOrderHom.comp f.toOrderHom)
        ((endPower F I.len R).symm a)) =
      endPower F K.len R (act g.toOrderHom ((endPower F J.len R).symm
        (endPower F J.len R (act f.toOrderHom ((endPower F I.len R).symm a)))))
    rw [act_comp, AlgEquiv.symm_apply_apply])

theorem powerAlgebra_map {I J : SimplexCategory} (f : I ⟶ J) (a : End (power F I.len)) :
    (powerAlgebra F R).map f a =
      endPower F J.len R (act f.toOrderHom ((endPower F I.len R).symm a)) := rfl

theorem powerAlgebra_natural {I J : SimplexCategory} (f : I ⟶ J)
    (a : Cochains F (Fin (I.len+1))) :
    (powerAlgebra F R).map f (endPower F I.len R a) = endPower F J.len R (act f.toOrderHom a) := by
  rw [powerAlgebra_map, AlgEquiv.symm_apply_apply]

omit [Preadditive D] [Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D] in
theorem powerGroup_natural {I J : SimplexCategory} (f : I ⟶ J) (a : Automorphisms F I.len) :
    (powerGroup F).map f (autPower F I.len a) = autPower F J.len (actAut f a) := by
  change autPower F J.len (actAut f ((autPower F I.len).symm (autPower F I.len a))) = _
  rw [MulEquiv.symm_apply_apply]

/-- Automorphism cofaces and codegeneracies are precisely restrictions to units. -/
theorem powerGroup_toEnd {I J : SimplexCategory} (f : I ⟶ J) (a : Aut (power F I.len)) :
    Aut.toEnd ((powerGroup F).map f a) =
      (powerAlgebra F R).map f (Aut.toEnd a) := by
  obtain ⟨b,rfl⟩ := (autPower F I.len).surjective a
  rw [powerGroup_natural, autPower_toEnd F _ R, autPower_toEnd F _ R,
    powerAlgebra_natural, actAut_toEnd]

end CatLib.TensorNerve
