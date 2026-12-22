/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:07:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Monoidal
public import CatLib.TensorCategory.Module.SeparableFunctor
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # Split counits give separable coefficient algebras -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory MonoidalCategory MonObj
open scoped ModuleCat
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {D : Type*} [Category* D] {L : ModuleCat.{u} A ⥤ D} {R : D ⥤ ModuleCat.{u} A}
  (a : L ⊣ R) (h : continuousRightExact k A (L ⋙ R))

abbrev composite : RightExactEnd k A := ⟨L ⋙ R,h⟩

@[instance_reducible] def monadAlg : MonObj (composite h) where
  one := ObjectProperty.homMk a.unit
  mul := ObjectProperty.homMk a.toMonad.μ
  one_mul := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    erw [unit_left]
    exact a.toMonad.left_unit X
  mul_one := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    erw [unit_right]
    exact a.toMonad.right_unit X
  mul_assoc := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change a.toMonad.μ.app ((L ⋙ R).obj X) ≫ a.toMonad.μ.app X =
      (α_ (composite h) (composite h) (composite h)).hom.hom.app X ≫
        (L ⋙ R).map (a.toMonad.μ.app X) ≫ a.toMonad.μ.app X
    rw [assoc_hom]
    erw [Category.id_comp]
    exact (a.toMonad.assoc X).symm

variable (s : 𝟭 D ⟶ R ⋙ L) (split : s ≫ a.counit = 𝟙 _)

include split in
theorem separable_monad :
    letI := monadAlg a h
    IsSeparableAlgebraObject (composite h) := by
  let := monadAlg a h
  let t : composite h ⟶ composite h ⊗ composite h :=
    ObjectProperty.homMk (Functor.whiskerRight (Functor.whiskerLeft L s) R)
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change R.map (a.counit.app (L.obj X)) ≫ R.map (s.app (L.obj X)) =
      R.map (L.map (R.map (s.app (L.obj X)))) ≫
        (α_ (composite h) (composite h) (composite h)).inv.hom.app X ≫
          R.map (a.counit.app (L.obj (R.obj (L.obj X))))
    rw [assoc_inv]
    erw [Category.id_comp,← R.map_comp,← R.map_comp]
    exact congrArg R.map (a.counit.naturality (s.app (L.obj X))).symm
  · apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change R.map (a.counit.app (L.obj X)) ≫ R.map (s.app (L.obj X)) =
      R.map (s.app (L.obj (R.obj (L.obj X)))) ≫
        (α_ (composite h) (composite h) (composite h)).hom.hom.app X ≫
          R.map (L.map (R.map (a.counit.app (L.obj X))))
    rw [assoc_hom]
    erw [Category.id_comp,← R.map_comp,← R.map_comp]
    exact congrArg R.map (s.naturality (a.counit.app (L.obj X)))
  · apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change R.map (s.app (L.obj X)) ≫ R.map (a.counit.app (L.obj X)) = 𝟙 (R.obj (L.obj X))
    rw [← R.map_comp,← NatTrans.comp_app,split,NatTrans.id_app]
    exact R.map_id _

end CatLib.ModuleEilenbergWatts
