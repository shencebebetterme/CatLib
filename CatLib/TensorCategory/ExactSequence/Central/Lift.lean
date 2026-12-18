/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:37:35 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Crossing

/-! # A right adjoint to the tensor functor on centers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace RelativeCenter
open TensorFunctor RelativeHalfBraiding
variable [ProjectionFormula a] (P : RelativeCenter F)

theorem right_transpose (Z : Center C) (h : Z.1 ⟶ R.obj P.1) (X : C) :
    h ▷ X ≫ (rightCrossing a P X).hom = (Z.2.β X).hom ≫ X ◁ h ↔
    ((a.homEquiv _ _).symm h) ▷ F.obj X ≫ (P.2.β X).hom =
      (mapCrossing F (Z.2.β X)).hom ≫ F.obj X ◁ ((a.homEquiv _ _).symm h) := by
  let test (f : Z.1 ⊗ X ⟶ X ⊗ R.obj P.1) :=
    μ F Z.1 X ≫ F.map f ≫ δ F X (R.obj P.1) ≫ F.obj X ◁ a.counit.app P.1
  have inj : Function.Injective test := fun _ _ e => right_ext a P e
  rw [← inj.eq_iff]
  simp only [test,Adjunction.homEquiv_counit,F.map_comp,assoc,← μ_natural_left_assoc,
    ← δ_natural_right_assoc,← mapCrossing_hom_assoc,rightCrossing_counit,
    comp_whiskerRight,whiskerLeft_comp]

def rightEquiv (Z : Center C) : ((push F).obj Z ⟶ P) ≃ (Z ⟶ rightObj a P) where
  toFun f := ⟨a.homEquiv _ _ f.f, fun X => (right_transpose a P Z _ X).mpr (by
    rw [Equiv.symm_apply_apply]; exact f.comm X)⟩
  invFun g := ⟨(a.homEquiv _ _).symm g.f,fun X => (right_transpose a P Z g.f X).mp (g.comm X)⟩
  left_inv f := Hom.ext ((a.homEquiv _ _).symm_apply_apply f.f)
  right_inv g := Center.ext _ _ ((a.homEquiv _ _).apply_symm_apply g.f)

def liftRight : Σ H : RelativeCenter F ⥤ Center C, push F ⊣ H := by
  let e := fun Z P => rightEquiv a P Z
  have natural (X Y : Center C) (P : RelativeCenter F) (f : X ⟶ Y) (g : (push F).obj Y ⟶ P) :
      e X P ((push F).map f ≫ g) = f ≫ e Y P g :=
    Center.ext _ _ (a.homEquiv_naturality_left f.f g.f)
  exact ⟨Adjunction.rightAdjointOfEquiv e natural,Adjunction.adjunctionOfEquivRight e natural⟩

theorem liftRight_counit : ((liftRight a).2.counit.app P).f = a.counit.app P.1 := by
  change (a.homEquiv _ _).symm (𝟙 _) = _
  rw [Adjunction.homEquiv_counit,F.map_id,id_comp]

end RelativeCenter
end CatLib
