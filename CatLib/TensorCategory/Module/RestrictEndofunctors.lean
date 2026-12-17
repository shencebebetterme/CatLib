/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:20:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Module.RegularModuleFunctors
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
  (P : ObjectProperty M) (closed : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m))
local notation "N" => ObjectProperty.FullSubcategory P

/-- Restriction of `F` to an action-stable full subcategory preserved by `F`. -/
def restrict (F : ModuleFunctor C M M) (hf : ∀ n : N, P (F.toFunctor.obj n.obj)) :
    letI := fullSubcategoryAction P closed
    ModuleFunctor C N N := by
  letI := fullSubcategoryAction P closed
  let R := P.lift (P.ι ⋙ F.toFunctor) hf
  letI : R.LaxLeftLinear C := {
    μₗ X n := P.homMk (μₗ F.toFunctor X n.obj)
    μₗ_naturality_left f n := P.hom_ext (μₗ_naturality_left F.toFunctor f n.obj)
    μₗ_naturality_right X _ _ f := P.hom_ext (μₗ_naturality_right F.toFunctor X f.hom)
    μₗ_associativity X Y n := P.hom_ext (μₗ_associativity F.toFunctor X Y n.obj)
    μₗ_unitality n := P.hom_ext (μₗ_unitality F.toFunctor n.obj) }
  letI (X : C) (n : N) : IsIso (μₗ R X n) :=
    (P.isoMk (X := X ⊙ₗ R.obj n) (Y := R.obj (X ⊙ₗ n)) (μₗIso F.toFunctor X n.obj)).isIso_hom
  letI := ModuleInternalHom.leftLinearOfIsIso (C := C) R
  exact ⟨R⟩

/-- A module-functor isomorphism `F ≅ Z ⊙ (−)` restricts to the corresponding
central translation for the inherited action. -/
def restrictCentralIso (F : ModuleFunctor C M M) (hf : ∀ n : N, P (F.toFunctor.obj n.obj))
    (Z : Center C) (u : F ≅ centralTranslation Z) :
    letI := fullSubcategoryAction P closed
    restrict P closed F hf ≅ centralTranslation (M := N) Z := by
  letI := fullSubcategoryAction P closed
  let R := restrict P closed F hf
  let S := centralTranslation (M := N) Z
  let e : R.toFunctor ≅ S.toFunctor := NatIso.ofComponents
    (fun n => P.isoMk ((forget.mapIso u).app n.obj)) (fun f => P.hom_ext (u.hom.hom.naturality f.hom))
  have h : IsModuleNatTrans C (F := R.toFunctor) (G := S.toFunctor) e.hom :=
    fun X n => P.hom_ext (u.hom.comm X n.obj)
  exact isoMk e h (IsModuleNatTrans.inv (F := R.toFunctor) (G := S.toFunctor) e h)

/-- Restrict a family of equivariant endofunctors, including its natural transformations. -/
def restrictFamily {B : Type*} [Category* B] (F : B ⥤ ModuleFunctor C M M)
    (hf : ∀ b (n : P.FullSubcategory), P ((F.obj b).toFunctor.obj n.obj)) :
    letI := fullSubcategoryAction P closed
    B ⥤ ModuleFunctor C N N := by
  letI := fullSubcategoryAction P closed
  exact {
    obj b := restrict P closed (F.obj b) (hf b)
    map {b d} f := {
      hom := { app n := P.homMk ((F.map f).hom.app n.obj)
               naturality m n g := P.hom_ext ((F.map f).hom.naturality g.hom) }
      comm X n := P.hom_ext ((F.map f).comm X n.obj) }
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
  let e : (id C N).toFunctor ≅ ((restrictFamily P closed F hf).obj (𝟙_ B)).toFunctor := NatIso.ofComponents
    (fun n => P.isoMk ((forget.mapIso u).app n.obj)) (fun f => P.hom_ext (u.hom.hom.naturality f.hom))
  have h : IsModuleNatTrans C (F := (id C N).toFunctor) (G := ((restrictFamily P closed F hf).obj (𝟙_ B)).toFunctor) e.hom :=
    fun X n => P.hom_ext (u.hom.comm X n.obj)
  exact isoMk e h (IsModuleNatTrans.inv (F := (id C N).toFunctor) (G := ((restrictFamily P closed F hf).obj (𝟙_ B)).toFunctor) e h)

def restrictTensorIso (a b : B) :
    letI := fullSubcategoryAction P closed
    (restrictFamily P closed F hf).obj a ⊗ (restrictFamily P closed F hf).obj b ≅ (restrictFamily P closed F hf).obj (a ⊗ b) := by
  letI := fullSubcategoryAction P closed
  let u := Functor.Monoidal.μIso F a b
  let S := ((restrictFamily P closed F hf).obj a).comp ((restrictFamily P closed F hf).obj b)
  let e : S.toFunctor ≅ ((restrictFamily P closed F hf).obj (a ⊗ b)).toFunctor := NatIso.ofComponents
    (fun n => P.isoMk ((forget.mapIso u).app n.obj)) (fun f => P.hom_ext (u.hom.hom.naturality f.hom))
  have h : IsModuleNatTrans C (F := S.toFunctor) (G := ((restrictFamily P closed F hf).obj (a ⊗ b)).toFunctor) e.hom :=
    fun X n => P.hom_ext (u.hom.comm X n.obj)
  exact isoMk e h (IsModuleNatTrans.inv (F := S.toFunctor) (G := ((restrictFamily P closed F hf).obj (a ⊗ b)).toFunctor) e h)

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
