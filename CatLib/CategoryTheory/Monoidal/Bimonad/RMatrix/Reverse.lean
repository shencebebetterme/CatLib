/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:01:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Forward

/-! # The second braiding hexagon on bimonad algebras -/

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

/-- Equation (56), with bracketings. -/
def Reverse : Prop := ∀ X Y Z : C,
  (α_ X Y Z).inv ≫ R.app (X ⊗ Y) Z ≫ (𝟙 (T.obj Z) ⊗ₘ δ T.toFunctor X Y) ≫
      (α_ (T.obj Z) (T.obj X) (T.obj Y)).inv =
    X ◁ R.app Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
      R.app X (T.obj Z) ▷ T.obj Y ≫ T.μ.app Z ▷ T.obj X ▷ T.obj Y

def ReverseModule : Prop := ∀ M N P : T.Algebra,
  (α_ M.A N.A P.A).inv ≫ R.sharp.app (M ⊗ N) P ≫ (α_ P.A M.A N.A).inv =
    M.A ◁ R.sharp.app N P ≫ (α_ M.A P.A N.A).inv ≫ R.sharp.app M P ▷ N.A

omit [IsBimonad T] in
theorem slideLeft (M P : T.Algebra) :
    R.app M.A (T.obj P.A) ≫ ((T.μ.app P.A ≫ P.a) ⊗ₘ M.a) =
      M.A ◁ P.a ≫ R.sharp.app M P := by
  have e := R.natural (𝟙 M.A) P.a
  rw [id_tensorHom,T.toFunctor.map_id,tensorHom_id] at e
  rw [P.assoc,sharp,← Category.assoc,e,Category.assoc,whiskerRight_comp_tensorHom]

theorem reverseModule (h : R.Reverse) : R.ReverseModule := by
  intro M N P
  have e := congrArg (fun f => f ≫ ((P.a ⊗ₘ M.a) ⊗ₘ N.a)) (h M.A N.A P.A)
  simp only [Category.assoc] at e
  rw [← associator_inv_naturality,tensorHom_comp_tensorHom_assoc,Category.id_comp,
    whiskerRight_comp_tensorHom,whiskerRight_comp_tensorHom,whiskerRight_comp_tensorHom,
    slideLeft,← tensorHom_comp_whiskerRight,← id_tensorHom M.A P.a] at e
  erw [← associator_inv_naturality_assoc,id_tensorHom,← whiskerLeft_comp_assoc,
    ← Category.assoc (R.app (M.A ⊗ N.A) P.A)] at e
  exact e

omit [IsBimonad T] in
theorem unitLeft (X Y : C) :
    T.η.app X ▷ T.obj Y ≫ R.sharp.app (T.free.obj X) (T.free.obj Y) =
      R.app X (T.obj Y) ≫ T.μ.app Y ▷ T.obj X := by
  have e := R.natural (T.η.app X) (𝟙 (T.obj Y))
  rw [tensorHom_id,T.toFunctor.map_id,id_tensorHom] at e
  change _ ≫ R.app (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) = _
  erw [← Category.assoc,e,Category.assoc,whiskerLeft_comp_tensorHom,T.right_unit]
  simp

@[reassoc]
theorem unitLeftPair (X Y Z : C) :
    ((T.η.app X ⊗ₘ T.η.app Y) ⊗ₘ T.η.app Z) ≫
      R.sharp.app (T.free.obj X ⊗ T.free.obj Y) (T.free.obj Z) =
    R.app (X ⊗ Y) Z ≫ (𝟙 (T.obj Z) ⊗ₘ δ T.toFunctor X Y) := by
  have e := R.natural (T.η.app X ⊗ₘ T.η.app Y) (T.η.app Z)
  change _ ≫ R.app (T.obj X ⊗ T.obj Y) (T.obj Z) ≫
    (T.μ.app Z ⊗ₘ (δ T.toFunctor _ _ ≫ (T.μ.app X ⊗ₘ T.μ.app Y))) = _
  erw [← Category.assoc,e,Category.assoc,tensorHom_comp_tensorHom,T.right_unit,
    ← δ_natural_assoc,tensorHom_comp_tensorHom,T.right_unit,T.right_unit]
  simp

theorem reverse_iff : R.Reverse ↔ R.ReverseModule := by
  refine ⟨R.reverseModule,fun h X Y Z => ?_⟩
  have e := congrArg (fun f => (T.η.app X ⊗ₘ T.η.app Y ⊗ₘ T.η.app Z) ≫ f)
    (h (T.free.obj X) (T.free.obj Y) (T.free.obj Z))
  erw [associator_inv_naturality_assoc,R.unitLeftPair_assoc X Y Z,
    tensorHom_comp_whiskerLeft_assoc,R.generators,tensorHom_def' _ (R.app Y Z),Category.assoc,
    associator_inv_naturality_left_assoc,← comp_whiskerRight,R.unitLeft,comp_whiskerRight] at e
  exact e

end Exchange
end CatLib.Bimonad
