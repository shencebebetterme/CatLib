/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:15:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSecondFamily
public import CatLib.TensorCategory.Module.PostcompositionAction
public import CatLib.TensorCategory.Module.ExactPair

/-! # The slice of a relative product intertwines dual evaluation and postcomposition -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type*} [Category* A] [MonoidalCategory A] (i : A ⥤ B) [i.Monoidal]
    {K : Type*} [Category* K] [MonoidalLeftAction A K]
variable [Abelian K] [Linear k K]
local notation "D" => DualModuleCategory C N k
local notation "U" => RightExactModuleFunctor A K P k

def mixedSlice :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action i M
    letI := RestrictAction.action i P
    ∀ (I : ModuleFunctor A K M), rightExactLinear k K M I.toFunctor → N ⥤ U := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action i M
  let := RestrictAction.action i P
  intro I h
  exact (rightExactModuleFunctor A K P k).lift (T.sliceFamily F i I) fun n =>
    rightExactLinear_comp k P (F := I.toFunctor) (G := Prod.sectL M n ⋙ (J)) h
      (T.tensor.property.1 n)

@[instance_reducible] def mixedLinear :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action i M
    letI := RestrictAction.action i P
    ∀ (I : ModuleFunctor A K M), ∀ (h : rightExactLinear k K M I.toFunctor),
    letI := T.secondMonoidal F
    letI := RestrictAction.action
      (reversedFunctor (T.secondLift F) ⋙ dualTensorFunctor k i P) (RightExactModuleFunctor A K P k)
    (T.mixedSlice F i I h).LeftLinear D := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action i M
  let := RestrictAction.action i P
  intro I h
  let := T.secondMonoidal F
  let := RestrictAction.action (reversedFunctor (T.secondLift F) ⋙ dualTensorFunctor k i P) U
  let L := T.mixedSlice F i I h
  let e (X : D) (n : N) : X ⊙ₗ L.obj n ≅ L.obj (X ⊙ₗ n) :=
    ObjectProperty.isoMk _ ((T.sliceMap F i X.unmop I).app n)
  let : L.LaxLeftLinear D := {
    μₗ := fun X n => (e X n).hom
    μₗ_naturality_left := fun {X Y} a n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext z
      exact T.second_map a.unmop (I.toFunctor.obj z) n
    μₗ_naturality_right := fun X {_ _} a => by
      apply ObjectProperty.hom_ext
      exact (T.sliceMap F i X.unmop I).hom.naturality a
    μₗ_associativity := fun X Y n => by
      rw [← Iso.inv_comp_eq,← Category.assoc]
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext z
      let m := I.toFunctor.obj z
      change ((𝟙 _ ≫ (𝟙 _ ≫ (μ (R) Y.unmop X.unmop).app ((J).obj (m,n)))) ≫
        (T.secondIso (Y.unmop ⊗ X.unmop) m n).hom) ≫ (J).map (𝟙 _) = _
      erw [Category.id_comp,Category.id_comp,CategoryTheory.Functor.map_id,Category.comp_id]
      exact T.secondTensor_app Y.unmop X.unmop m n
    μₗ_unitality := fun n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext z
      let m := I.toFunctor.obj z
      change ((η (R)).app ((J).obj (m,n)) ≫ 𝟙 _) ≫ 𝟙 _ =
        (T.secondIso (𝟙_ (H)) m n).hom ≫ (J).map (𝟙 _)
      erw [Category.comp_id,Category.comp_id,CategoryTheory.Functor.map_id,Category.comp_id]
      exact T.secondUnit_app m n }
  let (X : D) (n : N) : IsIso (μₗ L X n) := inferInstanceAs (IsIso (e X n).hom)
  exact ModuleInternalHom.leftLinearOfIsIso L

end CatLib.RelativeDeligneTensorProduct
