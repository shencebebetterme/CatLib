/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:20:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictStable
public import CatLib.TensorCategory.Module.DualCenterAction
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Restricting module endofunctors

When both the action of `C` and an endofunctor `F` preserve a full
subcategory `N ⊆ M`, the lineator restricts to `X ⊙ F(n) ≅ F(X ⊙ n)`.
Restriction commutes with composition of endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  (P : ObjectProperty M) (closed : IsModuleSubcategory C P)
local notation "N" => ObjectProperty.FullSubcategory P

/-- A module-functor isomorphism `F ≅ Z ⊙ (−)` restricts to the corresponding
central translation for the inherited action. -/
def restrictCentralIso (F : ModuleFunctor C M M) (hf : ∀ n : N, P (F.toFunctor.obj n.obj))
    (Z : Center C) (u : F ≅ centralTranslation Z) :
    letI := fullSubcategoryAction P closed
    restrict closed closed F hf ≅ centralTranslation (M := N) Z := by
  letI := fullSubcategoryAction P closed
  exact restrictIso closed closed (F := F) (G := centralTranslation Z)
    hf (fun m => closed Z.1 m.obj m.property) u

/-- Restrict a family of equivariant endofunctors, including its natural transformations. -/
def restrictFamily {B : Type*} [Category* B] (F : B ⥤ ModuleFunctor C M M)
    (hf : ∀ b (n : P.FullSubcategory), P ((F.obj b).toFunctor.obj n.obj)) :
    letI := fullSubcategoryAction P closed
    B ⥤ ModuleFunctor C N N := by
  letI := fullSubcategoryAction P closed
  exact {
    obj b := restrict closed closed (F.obj b) (hf b)
    map {b d} f := restrictHom closed closed (hf b) (hf d) (F.map f)
    map_id b := by
      apply Hom.ext; ext n
      exact congrArg (fun t => t.hom.app n.obj) (F.map_id b)
    map_comp f g := by
      apply Hom.ext; ext n
      exact congrArg (fun t => t.hom.app n.obj) (F.map_comp f g) }

section Tensor
variable {B : Type*} [Category* B] [MonoidalCategory B] (F : B ⥤ ModuleFunctor C M M) [F.Monoidal]
  (hf : ∀ b (n : P.FullSubcategory), P ((F.obj b).toFunctor.obj n.obj))
include hf

def restrictUnitIso :
    letI := fullSubcategoryAction P closed
    𝟙_ (ModuleFunctor C N N) ≅ (restrictFamily P closed F hf).obj (𝟙_ B) := by
  letI := fullSubcategoryAction P closed
  let u := Functor.Monoidal.εIso F
  exact restrictIso closed closed (F := id C M) (G := F.obj (𝟙_ B))
      (fun m => m.property) (hf _) u

def restrictTensorIso (a b : B) :
    letI := fullSubcategoryAction P closed
    (restrictFamily P closed F hf).obj a ⊗ (restrictFamily P closed F hf).obj b ≅ (restrictFamily P closed F hf).obj (a ⊗ b) := by
  letI := fullSubcategoryAction P closed
  let u := Functor.Monoidal.μIso F a b
  exact restrictIso closed closed (F := (F.obj a).comp (F.obj b)) (G := F.obj (a ⊗ b))
      (fun m => hf b ⟨_, hf a m⟩) (hf _) u

/-- If the family is strong monoidal for composition, its restriction is
strong monoidal with the original tensorator at each object of `N`. -/
@[instance_reducible] def restrictFamilyMonoidal :
    letI := fullSubcategoryAction P closed
    (restrictFamily P closed F hf).Monoidal := by
  letI := fullSubcategoryAction P closed
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := restrictUnitIso P closed F hf
    μIso := restrictTensorIso P closed F hf
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro a b f d; apply Hom.ext; ext n
    exact congrArg (fun t => t.hom.app n.obj) (Functor.LaxMonoidal.μ_natural_left F f d)
  · intro b d a f; apply Hom.ext; ext n
    exact congrArg (fun t => t.hom.app n.obj) (Functor.LaxMonoidal.μ_natural_right F a f)
  · intro a b d; apply Hom.ext; ext n
    exact congrArg (fun t => t.hom.app n.obj) (Functor.LaxMonoidal.associativity F a b d)
  · intro a; apply Hom.ext; ext n
    exact congrArg (fun t => t.hom.app n.obj) (Functor.LaxMonoidal.left_unitality F a)
  · intro a; apply Hom.ext; ext n
    exact congrArg (fun t => t.hom.app n.obj) (Functor.LaxMonoidal.right_unitality F a)
end Tensor
end CatLib.ModuleFunctor
