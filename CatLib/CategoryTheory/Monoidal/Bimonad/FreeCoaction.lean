/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:48:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Projection
public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf

/-! # The right Hopf operator at the unit -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

omit [MonoidalCategory C] [IsBimonad T] in
theorem free_ext {X : C} {M : T.Algebra} {f g : T.free.obj X ⟶ M}
    (h : T.η.app X ≫ f.f = T.η.app X ≫ g.f) : f = g :=
  (freeEquiv X M).injective h

omit [MonoidalCategory C] [IsBimonad T] in
@[reassoc]
theorem unit_free_map {X Y : C} (f : X ⟶ Y) :
    T.η.app X ≫ (T.free.map f).f = f ≫ T.η.app Y :=
  (T.unit_naturality C f).symm

def projection (M : T.Algebra) : T.free.obj M.A ⟶ M ⊗ T.free.obj (𝟙_ C) :=
  T.free.map (ρ_ M.A).inv ≫ rightOperator M (𝟙_ C)

theorem projection_iso (M : T.Algebra) [HasLeftDual M] : IsIso (projection M) := by
  let _ := rightOperator_iso M (𝟙_ C)
  unfold projection
  infer_instance

def RightPreHopf (T : Monad C) [IsBimonad T] := ∀ M : T.Algebra, IsIso (projection M)

theorem RightAntipode.rightHopf [LeftRigidCategory C] (s : RightAntipode T) : RightPreHopf T := by
  obtain ⟨d⟩ := s.rigid
  intro M
  exact projection_iso M

@[reassoc]
theorem unit_projection (M : T.Algebra) :
    T.η.app M.A ≫ (projection M).f = (ρ_ M.A).inv ≫ M.A ◁ T.η.app (𝟙_ C) := by
  rw [projection,Monad.Algebra.comp_f,← Category.assoc (T.η.app _),unit_free_map (T := T),
    Category.assoc,rightOperator_unit]

@[reassoc]
theorem projection_natural {M N : T.Algebra} (f : M ⟶ N) :
    T.free.map f.f ≫ projection N = projection M ≫ f ▷ T.free.obj (𝟙_ C) := by
  apply free_ext
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,← Category.assoc (T.η.app _),unit_free_map (T := T),
    Category.assoc,unit_projection,
    unit_projection_assoc]
  change f.f ≫ (ρ_ N.A).inv ≫ N.A ◁ T.η.app (𝟙_ C) =
    (ρ_ M.A).inv ≫ M.A ◁ T.η.app (𝟙_ C) ≫ f.f ▷ T.obj (𝟙_ C)
  rw [rightUnitor_inv_naturality_assoc,whisker_exchange]

@[reassoc]
theorem projection_counit (M : T.Algebra) :
    projection M ≫ M ◁ η T.free ≫ (ρ_ M).hom = action M := by
  apply free_ext
  rw [Monad.Algebra.comp_f,unit_projection_assoc]
  change (ρ_ M.A).inv ≫ M.A ◁ T.η.app (𝟙_ C) ≫ M.A ◁ η T.toFunctor ≫ (ρ_ M.A).hom =
    T.η.app M.A ≫ M.a
  rw [← whiskerLeft_comp_assoc,IsBimonad.unit_one,M.unit]
  simp

end CatLib.Bimonad
