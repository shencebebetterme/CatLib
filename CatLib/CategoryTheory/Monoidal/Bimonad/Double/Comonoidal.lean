/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:54:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Upstairs

/-! # The tensor comparison of the centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]

open Bimonad
variable (P : Relative U) [RigidCategory D] [RigidCategory C]

theorem delta_spec (X Y : C) (A : D) :
    (P (X ⊗ Y)).part.app A ≫ U.obj A ◁ δ P.monad.toFunctor X Y =
      (α_ _ _ _).hom ≫ X ◁ (P Y).part.app A ≫ (α_ _ _ _).inv ≫
        (P X).part.app A ▷ (P Y).obj ≫ (α_ _ _ _).hom := by
  let f := δ P.free X Y
  have h : P.crossing (X ⊗ Y) A ≫ U.obj A ◁ f.f =
      f.f ▷ U.obj A ≫ (α_ _ _ _).hom ≫ (P X).obj ◁ P.crossing Y A ≫
        (α_ _ _ _).inv ≫ P.crossing X A ▷ (P Y).obj ≫ (α_ _ _ _).hom := (f.comm A).symm
  have d : δ P.monad.toFunctor X Y = f.f := comp_id _
  have e : P.unit (X ⊗ Y) ≫ f.f = P.unit X ⊗ₘ P.unit Y := by
    have k := IsBimonad.unit_tensor (T := P.monad) X Y
    rw [d] at k
    exact k
  rw [d,← P.unit_crossing,assoc,h,← comp_whiskerRight_assoc,e,
    ← P.unit_crossing,← P.unit_crossing,tensorHom_def',comp_whiskerRight,assoc]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ P.unit Y) ▷ U.obj A ⊗≫
        (P.unit X ▷ ((P Y).obj ⊗ U.obj A) ≫ (P X).obj ◁ P.crossing Y A) ⊗≫
        P.crossing X A ▷ (P Y).obj ⊗≫ 𝟙 (U.obj A ⊗ (P X).obj ⊗ (P Y).obj) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem eta_spec (A : D) :
    (P (𝟙_ C)).part.app A ≫ U.obj A ◁ η P.monad.toFunctor =
       (λ_ _).hom ≫ (ρ_ _).inv := by
  let f := η P.free
  have h : P.crossing (𝟙_ C) A ≫ U.obj A ◁ f.f =
      f.f ▷ U.obj A ≫ (λ_ _).hom ≫ (ρ_ _).inv := (f.comm A).symm
  have d : η P.monad.toFunctor = f.f := comp_id _
  have e : P.unit (𝟙_ C) ≫ f.f = 𝟙 _ := by
    have k := IsBimonad.unit_one (T := P.monad)
    rw [d] at k
    exact k
  rw [d,← P.unit_crossing,assoc,h,← comp_whiskerRight_assoc,e,id_whiskerRight,id_comp]

end Relative

namespace Relative
open Bimonad Functor.OplaxMonoidal
variable {T : Monad C} [IsBimonad T] [RigidCategory C] [RigidCategory T.Algebra]
    (P : Relative T.forget)

theorem upstairs_delta (M N : T.Algebra) :
    (δ P.lifted.rel.monad.toFunctor M N).f = δ P.monad.toFunctor M.A N.A := by
  apply (P (M.A ⊗ N.A)).hom_ext
  intro A
  exact (congrArg T.forget.map (P.lifted.rel.delta_spec M N A)).trans
    (P.delta_spec M.A N.A A).symm

theorem upstairs_eta :
    (η P.lifted.rel.monad.toFunctor).f = η P.monad.toFunctor := by
  apply (P (𝟙_ C)).hom_ext
  intro A
  exact (congrArg T.forget.map (P.lifted.rel.eta_spec A)).trans (P.eta_spec A).symm

theorem delta_linear (M N : T.Algebra) :
    T.map (δ P.monad.toFunctor M.A N.A) ≫
        δ T.toFunctor (P.monad.obj M.A) (P.monad.obj N.A) ≫
          (((P.omega M.A).hom ≫ P.map M.a) ⊗ₘ ((P.omega N.A).hom ≫ P.map N.a)) =
      (P.omega (M.A ⊗ N.A)).hom ≫ P.map (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)) ≫
        δ P.monad.toFunctor M.A N.A := by
  rw [← P.upstairs_delta,← assoc (P.omega _).hom]
  exact (δ P.lifted.rel.monad.toFunctor M N).h

theorem eta_linear :
    T.map (η P.monad.toFunctor) ≫ η T.toFunctor =
      (P.omega (𝟙_ C)).hom ≫ P.map (η T.toFunctor) ≫ η P.monad.toFunctor := by
  rw [← P.upstairs_eta,← assoc]
  exact (η P.lifted.rel.monad.toFunctor).h

end Relative
end CatLib.HopfDouble
