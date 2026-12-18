/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:59:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Linearity

/-! # The first braiding hexagon on bimonad algebras -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

namespace Exchange
variable (R : Exchange T)

/-- Equation (57), with bracketings. -/
def Forward : Prop := ∀ X Y Z : C,
  (α_ X Y Z).hom ≫ R.app X (Y ⊗ Z) ≫ (δ T.toFunctor Y Z ⊗ₘ 𝟙 (T.obj X)) ≫
      (α_ (T.obj Y) (T.obj Z) (T.obj X)).hom =
    R.app X Y ▷ Z ≫ (α_ (T.obj Y) (T.obj X) Z).hom ≫
      T.obj Y ◁ R.app (T.obj X) Z ≫ T.obj Y ◁ T.obj Z ◁ T.μ.app X

def ForwardModule : Prop := ∀ M N P : T.Algebra,
  (α_ M.A N.A P.A).hom ≫ R.sharp.app M (N ⊗ P) ≫ (α_ N.A P.A M.A).hom =
    R.sharp.app M N ▷ P.A ≫ (α_ N.A M.A P.A).hom ≫ N.A ◁ R.sharp.app M P

omit [IsBimonad T] in
theorem slideRight (M P : T.Algebra) :
    R.app (T.obj M.A) P.A ≫ (P.a ⊗ₘ (T.μ.app M.A ≫ M.a)) =
      M.a ▷ P.A ≫ R.sharp.app M P := by
  have e := R.natural M.a (𝟙 P.A)
  rw [tensorHom_id,T.toFunctor.map_id,id_tensorHom] at e
  rw [M.assoc,sharp,← Category.assoc,e,Category.assoc,whiskerLeft_comp_tensorHom]

theorem forwardModule (h : R.Forward) : R.ForwardModule := by
  intro M N P
  have e := congrArg (fun f => f ≫ (N.a ⊗ₘ P.a ⊗ₘ M.a)) (h M.A N.A P.A)
  simp only [Category.assoc] at e
  rw [← associator_naturality,tensorHom_comp_tensorHom_assoc,Category.id_comp,
    whiskerLeft_comp_tensorHom,whiskerLeft_comp_tensorHom,whiskerLeft_comp_tensorHom,
    slideRight,← tensorHom_comp_whiskerLeft,← tensorHom_id M.a] at e
  erw [← associator_naturality_assoc,tensorHom_id,← comp_whiskerRight_assoc,
    ← Category.assoc (R.app M.A (N.A ⊗ P.A))] at e
  exact e

omit [IsBimonad T] in
theorem unitRight (X Y : C) :
    T.obj X ◁ T.η.app Y ≫ R.sharp.app (T.free.obj X) (T.free.obj Y) =
      R.app (T.obj X) Y ≫ T.obj Y ◁ T.μ.app X := by
  have e := R.natural (𝟙 (T.obj X)) (T.η.app Y)
  rw [id_tensorHom,T.toFunctor.map_id,tensorHom_id] at e
  change _ ≫ R.app (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) = _
  erw [← Category.assoc,e,Category.assoc,whiskerRight_comp_tensorHom,T.right_unit]
  simp

omit [IsBimonad T] in
theorem generators (X Y : C) :
    (T.η.app X ⊗ₘ T.η.app Y) ≫ R.sharp.app (T.free.obj X) (T.free.obj Y) = R.app X Y :=
  congrArg (fun S => S.app X Y) R.sharp_flat

@[reassoc]
theorem unitRightPair (X Y Z : C) :
    (T.η.app X ⊗ₘ T.η.app Y ⊗ₘ T.η.app Z) ≫
      R.sharp.app (T.free.obj X) (T.free.obj Y ⊗ T.free.obj Z) =
    R.app X (Y ⊗ Z) ≫ (δ T.toFunctor Y Z ⊗ₘ 𝟙 (T.obj X)) := by
  have e := R.natural (T.η.app X) (T.η.app Y ⊗ₘ T.η.app Z)
  change _ ≫ R.app (T.obj X) (T.obj Y ⊗ T.obj Z) ≫
    ((δ T.toFunctor _ _ ≫ (T.μ.app Y ⊗ₘ T.μ.app Z)) ⊗ₘ T.μ.app X) = _
  erw [← Category.assoc,e,Category.assoc,tensorHom_comp_tensorHom,T.right_unit,
    ← δ_natural_assoc,tensorHom_comp_tensorHom,T.right_unit,T.right_unit]
  simp

theorem forward_iff : R.Forward ↔ R.ForwardModule := by
  refine ⟨R.forwardModule,fun h X Y Z => ?_⟩
  have e := congrArg (fun f => ((T.η.app X ⊗ₘ T.η.app Y) ⊗ₘ T.η.app Z) ≫ f)
    (h (T.free.obj X) (T.free.obj Y) (T.free.obj Z))
  erw [associator_naturality_assoc,R.unitRightPair_assoc X Y Z,
    tensorHom_comp_whiskerRight_assoc,R.generators,tensorHom_def (R.app X Y),Category.assoc,
    associator_naturality_right_assoc,← whiskerLeft_comp,R.unitRight,whiskerLeft_comp] at e
  exact e

end Exchange
end CatLib.Bimonad
