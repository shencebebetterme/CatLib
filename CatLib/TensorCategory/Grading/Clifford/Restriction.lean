/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:15:46 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.ExactProduct

/-! # Restriction of exact graded module functors to a chosen component -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped CategoryTheory.Prod
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable {N : Type*} [Category* N] [Abelian N] [MonoidalLeftAction C N]
    [∀ n : N, (actionRight C n).Additive] (V : GradedModule γ I N)
local notation "A" => (γ.sector x x).obj.FullSubcategory
local notation "P₀" => (W.part x).obj
local notation "Q₀" => (V.part x).obj
local notation "P₁" => (W.part x).obj.FullSubcategory
local notation "Q₁" => (V.part x).obj.FullSubcategory

namespace GradedModule

def isExact (C M N : Type*) [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] : ObjectProperty (ModuleFunctor C M N) :=
  fun F => PreservesFiniteLimits F.toFunctor ∧ PreservesFiniteColimits F.toFunctor

def graded : ObjectProperty (ModuleFunctor C M N) :=
  fun F => isExact C M N F ∧ ∀ ⦃y m⦄, (W.part y).obj m → (V.part y).obj (F.toFunctor.obj m)

abbrev Graded := (W.graded V).FullSubcategory
abbrev Slice := (isExact (A) (P₁) (Q₁)).FullSubcategory

def restrictObj (F : W.Graded V) : ModuleFunctor (A) (P₁) (Q₁) := by
  let J := F.obj.toFunctor
  let R := (Q₀).lift ((P₀).ι ⋙ J) (fun n => F.property.2 n.property)
  letI : R.LaxLeftLinear (A) := {
    μₗ X n := (Q₀).homMk (μₗ J X.obj n.obj)
    μₗ_naturality_left {_ _} f n := (Q₀).hom_ext (μₗ_naturality_left J f.hom n.obj)
    μₗ_naturality_right X {_ _} f := (Q₀).hom_ext (μₗ_naturality_right J X.obj f.hom)
    μₗ_associativity X Y n := (Q₀).hom_ext (μₗ_associativity J X.obj Y.obj n.obj)
    μₗ_unitality n := (Q₀).hom_ext (μₗ_unitality (C := C) J n.obj) }
  letI (X : A) (n : P₁) : IsIso (μₗ R X n) :=
    ((Q₀).isoMk (X := X ⊙ₗ R.obj n) (Y := R.obj (X ⊙ₗ n)) (μₗIso J X.obj n.obj)).isIso_hom
  exact { toFunctor := R, linear := ModuleInternalHom.leftLinearOfIsIso (C := A) R }

def restrict (F : W.Graded V) : W.Slice x V := by
  let R := W.restrictObj x V F
  obtain ⟨a,b⟩ := F.property.1
  have : PreservesFiniteLimits (R.toFunctor ⋙ (Q₀).ι) :=
    inferInstanceAs (PreservesFiniteLimits ((P₀).ι ⋙ F.obj.toFunctor))
  have : PreservesFiniteColimits (R.toFunctor ⋙ (Q₀).ι) :=
    inferInstanceAs (PreservesFiniteColimits ((P₀).ι ⋙ F.obj.toFunctor))
  exact ⟨R,preservesFiniteLimits_of_reflects_of_preserves _ (Q₀).ι,
    preservesFiniteColimits_of_reflects_of_preserves _ (Q₀).ι⟩

def restriction : W.Graded V ⥤ W.Slice x V where
  obj := W.restrict x V
  map {_ _} u := ObjectProperty.homMk {
    hom := {
      app n := (Q₀).homMk (u.hom.hom.app n.obj)
      naturality := fun _ _ f => (Q₀).hom_ext (u.hom.hom.naturality f.hom) }
    comm := fun X n => (Q₀).hom_ext (u.hom.comm X.obj n.obj) }
  map_id _ := rfl
  map_comp _ _ := rfl

end GradedModule
end CatLib.TensorGrading
