/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:00:13 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Algebra
public import CatLib.TensorCategory.ExactSequence.Central.MonoidalAlgebras

/-! # The adjunction monad as tensoring by the induced central algebra -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
local notation "M" => Mon.X (inducedUnitAlgebra a)
local notation "P" => rightModuleMonad (M)
set_option backward.isDefEq.respectTransparency false

def moduleObj (V : D) : RightModules (M) :=
  letI := leftAction F
  ModuleInternalHom.homModule (unitInternalHom a (𝟙_ D)) (unitInternalHom a V)

theorem act_eq (V : D) :
    act a V = μ R V (𝟙_ D) ≫ R.map (ρ_ V).hom := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,act_counit,F.map_comp,assoc]
  erw [a.counit.naturality,Adjunction.map_μ_comp_counit_app_tensor_assoc]
  rfl

theorem act_natural {V W : D} (f : V ⟶ W) :
    (R.map f ▷ (M)) ≫ act a W = act a V ≫ R.map f := by
  rw [act_eq,act_eq]
  erw [μ_natural_left_assoc,← R.map_comp,rightUnitor_naturality,R.map_comp,assoc]

/-- Extend the adjunction unit as a module map. -/
def freeToModule (X : C) : (P).free.obj X ⟶ moduleObj a (F.obj X) :=
  extend _ (a.unit.app X)

theorem freeToModule_eq (X : C) :
    (freeToModule a X).f = projLeft a X (𝟙_ D) ≫ R.map (ρ_ (F.obj X)).hom := by
  change (a.unit.app X ▷ (M)) ≫ act a (F.obj X) = _
  rw [act_eq,left_eq,assoc]
  rfl

def centralMap : (P).toFunctor ⟶ (T).toFunctor where
  app X := (freeToModule a X).f
  naturality {X Y} f := by
    change (f ▷ (M)) ≫ (a.unit.app Y ▷ (M)) ≫ act a (F.obj Y) =
      ((a.unit.app X ▷ (M)) ≫ act a (F.obj X)) ≫ R.map (F.map f)
    rw [assoc (a.unit.app X ▷ (M))]
    erw [← comp_whiskerRight_assoc,a.unit.naturality f,comp_whiskerRight_assoc,
      Functor.comp_map,act_natural a (F.map f)]

theorem induced_action (V : D) :
    (centralMap a).app (R.obj V) ≫ R.map (a.counit.app V) = act a V := by
  change ((a.unit.app (R.obj V) ▷ (M)) ≫ act a (F.obj (R.obj V))) ≫ _ = _
  erw [assoc,← act_natural,← comp_whiskerRight_assoc,a.right_triangle_components,
    id_whiskerRight,id_comp]
  rfl

def centralHom : (P) ⟶ (T) where
  toNatTrans := centralMap a
  app_η X := gen (moduleObj a (F.obj X)) (a.unit.app X)
  app_μ X := by
    change (P).μ.app _ ≫ _ = (_ ≫ (centralMap a).app (R.obj (F.obj X))) ≫
      R.map (a.counit.app (F.obj X))
    rw [assoc,induced_action]
    exact (freeToModule a X).h.symm

variable [ProjectionFormula a]

instance centralMap_iso (X : C) : IsIso ((centralMap a).app X) := by
  change IsIso (freeToModule a X).f
  rw [freeToModule_eq]
  infer_instance

def centralIso : (P) ≅ (T) :=
  letI : IsIso (centralMap a) := NatIso.isIso_of_isIso_app _
  MonadIso.mk (asIso (centralMap a)) (centralHom a).app_η (centralHom a).app_μ

def centralEquiv : (T).Algebra ≌ RightModules (M) :=
  (Monad.algebraEquivOfIsoMonads (centralIso a)).symm

end CatLib.MonoidalEM
