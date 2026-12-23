/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:36:27 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Unit
public import CatLib.TensorCategory.Module.LineatorTransport
public import CatLib.TensorCategory.ExactSequence.FiveLemma

/-! # The kernel acts on sums of units via the original quotient -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

namespace Ordinary
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] idTensor sub finite inc
local notation "T" => tensorKernel (𝟭 C)
local notation "J" => (T).ι
local notation "K" => (T).FullSubcategory
local notation "E" => (units k C).vectors k
local notation "P" => s.vectors k
local notation "G" => i ⋙ F

def restrict : A ⥤ (K) := (T).lift (G) s.trivial

local notation "R" => restrict k s

instance : (R).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := ObjectProperty.isoMk _ (εIso (G))
  μIso X Y := ObjectProperty.isoMk _ (μIso (G) X Y)
  μIso_hom_natural_left := fun f Y => ObjectProperty.hom_ext _ (μ_natural_left (G) f Y)
  μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _ (μ_natural_right (G) X f)
  associativity := fun X Y Z => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.associativity (G) X Y Z)
  left_unitality := fun X => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality (G) X)
  right_unitality := fun X => ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality (G) X) }

instance : (R).Additive := inferInstanceAs ((T).lift (G) s.trivial).Additive

open ShortComplex

omit [IsAlgClosed k] in
theorem tensor : IsTensorFunctor k (R) := by
  let := IsTensorFunctor.compose k i F
  let : (R).Faithful := inferInstanceAs ((T).lift (G) s.trivial).Faithful
  let : (R).Linear k := ⟨fun {X Y} f r => ObjectProperty.hom_ext _ ((G).map_smul r f)⟩
  let := TensorFunctor.limits k (F := (J))
  let := TensorFunctor.colimits k (F := (J))
  refine { exactSeq := fun S h => ?_ }
  apply ShortExact.reflects_shortExact_of_faithful (J)
  exact IsTensorFunctor.exactSeq (k := k) (F := (G)) S h

@[instance_reducible] def inclusion :
    letI := RestrictAction.action F C
    letI := RestrictAction.action i C
    letI := RestrictAction.action (R) (K)
    (J).LeftLinear A := by
  let := RestrictAction.action F C
  let := RestrictAction.action i C
  let := RestrictAction.action (R) (K)
  let : (J).LaxLeftLinear A := {
    μₗ X m := 𝟙 _
    μₗ_naturality_left := by intro X Y f m; rw [Category.comp_id,Category.id_comp]; rfl
    μₗ_naturality_right := by intro X m n f; rw [Category.comp_id,Category.id_comp]; rfl
    μₗ_associativity := by
      intro X Y m
      rw [Category.id_comp,Category.comp_id,actionHomRight_id,Category.comp_id]
      change (δ (G) X Y ▷ m.obj ≫ (α_ _ _ _).hom) =
        F.map (δ i X Y) ▷ m.obj ≫ δ F _ _ ▷ m.obj ≫ (α_ _ _ _).hom
      change (F.map (δ i X Y) ≫ δ F _ _) ▷ m.obj ≫ _ = _
      rw [comp_whiskerRight,Category.assoc]
      rfl
    μₗ_unitality := by
      intro m
      rw [Category.id_comp]
      change F.map (η i) ▷ m.obj ≫ η F ▷ m.obj ≫ (λ_ _).hom =
        (F.map (η i) ≫ η F) ▷ m.obj ≫ (λ_ _).hom
      rw [comp_whiskerRight,Category.assoc] }
  exact ModuleLineator.strong _

end Ordinary
end CatLib.TensorExactSequence
