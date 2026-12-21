/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:00:32 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.TranslateProduct
public import CatLib.TensorCategory.Module.LeftProductComparison

/-! # Transport of translated submodules along a neutral module equivalence -/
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


attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule
open SubcategoryAction
set_option maxHeartbeats 1100000

instance submodule_scalar (D : ObjectProperty C) [D.IsMonoidal] (P : ObjectProperty M)
    [SubcategoryAction.Stable D P] (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ m : M, (actionRight C m).Linear k] (p : P.FullSubcategory) :
    (actionRight D.FullSubcategory p).Linear k where
  map_smul {_ _} f r := P.hom_ext ((actionRight C p.obj).map_smul r f.hom)

omit [Abelian C] in
theorem restricted_rex (D : ObjectProperty C) [D.IsMonoidal] (P : Topologizing M)
    [SubcategoryAction.Stable D P.obj] (k : Type*) [Field k] [Linear k M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    (A : D.FullSubcategory) :
    rightExactLinear k P.obj.FullSubcategory P.obj.FullSubcategory
      (actionLeft P.obj.FullSubcategory A) :=
  rightExactLinear_of_fullyFaithful k P.obj.ι _ (P.obj.ι ⋙ actionLeft M A.obj) (Iso.refl _)

namespace Strong
variable (s : γ.Strong) (g : G) (i : submodules γ M)
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).PreservesMonomorphisms]
    [∀ X : C, (actionLeft M X).PreservesEpimorphisms]
local notation "D" => γ.grade 1
local notation "L" => γ.grade g
local notation "N" => i.val.obj
local notation "Q" => Topologizing.obj (Subtype.val (s.shift g i))
variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]

universe u v
def productSlices : (s.relativeProduct.{v,u} g i k).tensor.obj.LeftSlices (D).FullSubcategory :=
  s.slices g i

/-- Galindo, Corollary 4.3, with the left action inherited from the neutral category. -/
def compare (j : submodules γ M)
    (F : ModuleEquivalence (D).FullSubcategory (N).FullSubcategory j.val.obj.FullSubcategory) :
    ModuleEquivalence (D).FullSubcategory (Q).FullSubcategory (s.shift g j).val.obj.FullSubcategory := by
  let : F.toFunctor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  exact (s.productSlices g i k).compare (s.productSlices g j k) F
    (restricted_rex D (s.shift g i).val k) (restricted_rex D (s.shift g j).val k)

end Strong
end CatLib.TensorGrading
