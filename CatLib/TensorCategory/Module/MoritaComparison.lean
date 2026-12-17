/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:03:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaHom

/-! # Factorization through the Morita functor (EGNO 7.12.16)

If the input functor factors as `A ⋙ B` through `M`, then applying an
equivariant functor `T` after postcomposition by `A ⋙ B` is itself
postcomposition by `A ⋙ T(B)`. This is the lineator of `T` at `H ⋙ A`,
with associators inserted to account for the order of composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Action
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    {P : Type*} [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

variable (A : RightExactModuleFunctor C N M k)

namespace MoritaComparison

/-- The acting endofunctor `H ⋙ A`. -/
def composite (H : X) : D := mop (mop ((postcompose M A).obj H))

/-- Whisker the morphism by `A`, then pass to the double tensor reverse. -/
def compositeMap {H I : X} (f : H ⟶ I) : composite A H ⟶ composite A I :=
  ((postcompose M A).map f).mop.mop

/-- Associativity compares the actions of `a ⋙ (H ⋙ A)` and `(a ⋙ H) ⋙ A`. -/
def compositeTensor (a : D) (H : X) : a ⊗ composite A H ⟶ composite A (a ⊙ₗ H) :=
  (ObjectProperty.homMk (P := rightExactModuleFunctor C M M k)
    (ModuleFunctor.compAssoc a.unmop.unmop.obj H.obj A.obj).inv).mop.mop

variable (B : RightExactModuleFunctor C M P k)

/-- Move the parentheses from the acting endofunctor to the factorized functor. -/
def reassociate (H : X) :
    composite A H ⊙ₗ B ≅ (postcompose M ((precompose P A).obj B)).obj H :=
  ObjectProperty.isoMk _ (ModuleFunctor.compAssoc H.obj A.obj B.obj)

@[reassoc]
private theorem reassociate_natural {H I : X} (f : H ⟶ I) :
    compositeMap A f ⊵ₗ B ≫ (reassociate A B I).hom =
      (reassociate A B H).hom ≫ (postcompose M ((precompose P A).obj B)).map f := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change B.obj.toFunctor.map (A.obj.toFunctor.map (f.hom.hom.app m)) ≫ 𝟙 _ =
    𝟙 _ ≫ B.obj.toFunctor.map (A.obj.toFunctor.map (f.hom.hom.app m))
  simp

@[reassoc]
private theorem reassociate_action (a : D) (H : X) :
    a ⊴ₗ (reassociate A B H).hom ≫ (postLineator M ((precompose P A).obj B) a H).hom =
      (αₗ a (composite A H) B).inv ≫ compositeTensor A a H ⊵ₗ B ≫
        (reassociate A B (a ⊙ₗ H)).hom := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ B.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _
  simp

variable (J : RightExactModuleFunctor C M N k) (T : ModuleFunctor (DualModuleCategory C M k)ᴹᵒᵖ
    (RightExactModuleFunctor C M N k) (RightExactModuleFunctor C M P k))
open Functor.LeftLinear

set_option maxHeartbeats 1200000 in
/-- The natural comparison on functors, given by the lineator at `H ⋙ A`. -/
def comparisonIso :
    (postcompose M ((precompose P A).obj (T.toFunctor.obj J))) ≅
      (postcompose M ((precompose N A).obj J)) ⋙ T.toFunctor :=
  NatIso.ofComponents (fun H =>
    (reassociate A (T.toFunctor.obj J) H).symm ≪≫
    μₗIso T.toFunctor (composite A H) J ≪≫ T.toFunctor.mapIso (reassociate A J H)) (by
      intro H I f
      apply (cancel_epi (reassociate A (T.toFunctor.obj J) H).hom).mp
      change _ ≫ _ ≫ (reassociate A (T.toFunctor.obj J) I).inv ≫
          μₗ T.toFunctor (composite A I) J ≫ T.toFunctor.map (reassociate A J I).hom =
        _ ≫ ((reassociate A (T.toFunctor.obj J) H).inv ≫
          μₗ T.toFunctor (composite A H) J ≫ T.toFunctor.map (reassociate A J H).hom) ≫
            T.toFunctor.map ((postcompose M ((precompose N A).obj J)).map f)
      rw [← reassociate_natural_assoc, Iso.hom_inv_id_assoc, Category.assoc,
        Iso.hom_inv_id_assoc, μₗ_naturality_left_assoc, ← Functor.map_comp,
        reassociate_natural, Functor.map_comp, Category.assoc])

set_option maxHeartbeats 1000000 in
/-- Compatibility with the action is the associativity axiom of the lineator of `T`. -/
theorem comparison_comm :
    IsModuleNatTrans D
      (F := (equivariantPostcompose M ((precompose P A).obj (T.toFunctor.obj J))).toFunctor)
      (G := ((equivariantPostcompose M ((precompose N A).obj J)).comp T).toFunctor)
      (comparisonIso A J T).hom := by
  intro a H
  apply (cancel_epi (a ⊴ₗ (reassociate A (T.toFunctor.obj J) H).hom)).mp
  change _ ≫ (postLineator M ((precompose P A).obj (T.toFunctor.obj J)) a H).hom ≫
      (reassociate A (T.toFunctor.obj J) (a ⊙ₗ H)).inv ≫
      μₗ T.toFunctor (composite A (a ⊙ₗ H)) J ≫ T.toFunctor.map (reassociate A J (a ⊙ₗ H)).hom =
    _ ≫ a ⊴ₗ ((reassociate A (T.toFunctor.obj J) H).inv ≫
      μₗ T.toFunctor (composite A H) J ≫ T.toFunctor.map (reassociate A J H).hom) ≫
      μₗ T.toFunctor a ((postcompose M ((precompose N A).obj J)).obj H) ≫
      T.toFunctor.map (postLineator M ((precompose N A).obj J) a H).hom
  rw [reassociate_action_assoc, Iso.hom_inv_id_assoc, μₗ_naturality_left_assoc,
    ← Category.assoc (a ⊴ₗ _), ← actionHomRight_comp, Iso.hom_inv_id_assoc,
    actionHomRight_comp, Category.assoc, μₗ_naturality_right_assoc,
    ← Functor.map_comp _ (a ⊴ₗ _), reassociate_action, Functor.map_comp,
    Functor.map_comp, μₗ_associativity_inv_assoc]

end MoritaComparison

open MoritaComparison
variable (J : RightExactModuleFunctor C M N k) (T : ModuleFunctor (DualModuleCategory C M k)ᴹᵒᵖ
    (RightExactModuleFunctor C M N k) (RightExactModuleFunctor C M P k))

/-- The rank-one comparison without abelian or exactness assumptions on the Hom categories. -/
def equivariantPostcomposeComparison :
    equivariantPostcompose M ((precompose P A).obj (T.toFunctor.obj J)) ≅
      (equivariantPostcompose M ((precompose N A).obj J)).comp T :=
  ModuleFunctor.isoMk (comparisonIso A J T) (comparison_comm A J T)
    (IsModuleNatTrans.inv (F := (equivariantPostcompose M
        ((precompose P A).obj (T.toFunctor.obj J))).toFunctor)
      (G := ((equivariantPostcompose M ((precompose N A).obj J)).comp T).toFunctor)
      (comparisonIso A J T) (comparison_comm A J T))

end Action

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

/-- Postcomposition through `M` remains representable after applying `T`. -/
def moritaHomComparison (exactN : IsExactModuleAction C N) (exactP : IsExactModuleAction C P)
    (A : RightExactModuleFunctor C N M k) (B : X) :
    letI := RightExactModuleFunctor.abelian k C M N
    letI := RightExactModuleFunctor.abelian k C M P
    ∀ T : RightExactModuleFunctor D X Y k,
      (moritaHom k M exactN exactP).obj ((precompose P A).obj (T.obj.toFunctor.obj B)) ≅
        (postcompose X T).obj ((moritaHom k M exactN exactN).obj ((precompose N A).obj B)) := by
  letI := RightExactModuleFunctor.abelian k C M N
  letI := RightExactModuleFunctor.abelian k C M P
  intro T
  exact ObjectProperty.isoMk _ (equivariantPostcomposeComparison A B T.obj)

end CatLib.DualModuleCategory
