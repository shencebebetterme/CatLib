/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:37:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Preservation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functor

/-! # The canonical invertible exchange T Z ≅ Z T -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]
namespace Relative
variable (P : Relative T.forget) [RightRigidCategory C] [RigidCategory T.Algebra]

def operator (T : Monad C) [IsBimonad T] (X : C) :
    (T.forget ⋙ tensorLeft X) ⋙ T.toFunctor ⟶ T.forget ⋙ tensorLeft (T.obj X) where
  app M := (leftOperator X M).f
  naturality _ _ f := (leftFamily T X).natural f

instance operator_iso (X : C) : IsIso (operator T X) := by
  have i (M : T.Algebra) : IsIso ((operator T X).app M) :=
    letI := leftOperator_iso X M
    T.forget.map_isIso (leftOperator X M)
  exact NatIso.isIso_of_isIso_app _

def omega (X : C) : T.obj (P X).obj ≅ (P (T.obj X)).obj :=
  (preserve (P X)).iso ((P (T.obj X)).pre (asIso (operator T X)))

def image (X : C) (M : T.Algebra) :
    T.obj (X ⊗ M.A) ⟶ M.A ⊗ T.obj (P X).obj :=
  T.map ((P X).part.app M) ≫ (rightOperator M (P X).obj).f

@[reassoc]
theorem omega_spec (X : C) (M : T.Algebra) :
    P.image X M ≫ M.A ◁ (P.omega X).hom =
      (leftOperator X M).f ≫ (P (T.obj X)).part.app M :=
  (preserve (P X)).fac (((P (T.obj X)).pre (asIso (operator T X))).part) M

theorem image_ext {X N : C} {f g : T.obj (P X).obj ⟶ N}
    (h : ∀ M : T.Algebra, P.image X M ≫ M.A ◁ f = P.image X M ≫ M.A ◁ g) : f = g :=
  (preserve (P X)).hom_ext h

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
@[reassoc]
theorem image_map {X Y : C} (f : X ⟶ Y) (M : T.Algebra) :
    P.image X M ≫ M.A ◁ T.map (P.map f) = T.map (f ▷ M.A) ≫ P.image Y M := by
  have n : T.map (M.A ◁ P.map f) ≫ (rightOperator M (P Y).obj).f =
      (rightOperator M (P X).obj).f ≫ M.A ◁ T.map (P.map f) := (rightLift T M).natural _
  have e : (P X).part.app M ≫ M.A ◁ P.map f = f ▷ M.A ≫ (P Y).part.app M := P.natural f M
  rw [image,image,assoc,← n,← T.map_comp_assoc,e,T.map_comp,assoc]

def exchange : P.functor ⋙ T.toFunctor ≅ T.toFunctor ⋙ P.functor :=
  NatIso.ofComponents P.omega (by
    intro X Y f
    apply P.image_ext
    intro M
    change _ ≫ M.A ◁ (T.map (P.map f) ≫ (P.omega Y).hom) =
      _ ≫ M.A ◁ ((P.omega X).hom ≫ P.map (T.map f))
    have l : T.map (f ▷ M.A) ≫ (leftOperator Y M).f =
        (leftOperator X M).f ≫ T.map f ▷ M.A := (leftLift T M).cell.naturality f
    rw [whiskerLeft_comp,whiskerLeft_comp,P.image_map_assoc,P.omega_spec_assoc,P.omega_spec,
      ← assoc,l,assoc]
    exact congrArg ((leftOperator X M).f ≫ ·) (P.natural (T.map f) M).symm)

theorem exchange_unit (X : C) :
    T.η.app (P X).obj ≫ (P.omega X).hom = P.map (T.η.app X) := by
  apply (P X).hom_ext
  intro M
  change (P X).part.app M ≫ M.A ◁ (_ ≫ _) = (P X).part.app M ≫ M.A ◁ _
  have eq : (P X).part.app M ≫ M.A ◁ T.η.app (P X).obj =
      T.η.app (X ⊗ M.A) ≫ P.image X M := by
    erw [image,← T.unit_naturality_assoc C ((P X).part.app M),rightOperator_unit]
  erw [whiskerLeft_comp,← assoc,eq,assoc,P.omega_spec,← assoc,leftOperator_unit,P.natural]
  rfl


def image₂ (X : C) (M : T.Algebra) :=
  T.map (P.image X M) ≫ (rightOperator M (T.obj (P X).obj)).f

theorem image₂_ext {X N : C} {f g : T.obj (T.obj (P X).obj) ⟶ N}
    (h : ∀ M : T.Algebra, P.image₂ X M ≫ M.A ◁ f = P.image₂ X M ≫ M.A ◁ g) : f = g :=
  (preserve (preserve (P X))).hom_ext h

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
@[reassoc]
theorem image_mul (X : C) (M : T.Algebra) :
    P.image₂ X M ≫ M.A ◁ T.μ.app (P X).obj =
      T.μ.app (X ⊗ M.A) ≫ P.image X M := by
  have e : T.μ.app (M.A ⊗ (P X).obj) ≫ (rightOperator M (P X).obj).f =
      T.map (rightOperator M (P X).obj).f ≫ (rightOperator M (T.obj (P X).obj)).f ≫
        M.A ◁ T.μ.app (P X).obj := (rightLift T M).mul _
  rw [image₂,image,T.map_comp,assoc,assoc,← e]
  exact (T.μ.naturality_assoc ((P X).part.app M) (rightOperator M (P X).obj).f).trans rfl

@[reassoc]
theorem image_exchange (X : C) (M : T.Algebra) :
    P.image₂ X M ≫ M.A ◁ T.map (P.omega X).hom =
      T.map (leftOperator X M).f ≫ P.image (T.obj X) M := by
  have e : T.map (M.A ◁ (P.omega X).hom) ≫ (rightOperator M (P (T.obj X)).obj).f =
      (rightOperator M (T.obj (P X).obj)).f ≫ M.A ◁ T.map (P.omega X).hom :=
    (rightLift T M).natural _
  rw [image₂,assoc,← e,← T.map_comp_assoc,P.omega_spec,T.map_comp,assoc]
  rfl

theorem exchange_mul (X : C) :
    T.μ.app (P X).obj ≫ (P.omega X).hom =
      T.map (P.omega X).hom ≫ (P.omega (T.obj X)).hom ≫ P.map (T.μ.app X) := by
  apply P.image₂_ext
  intro M
  have n : (P (T.obj (T.obj X))).part.app M ≫ M.A ◁ P.map (T.μ.app X) =
      T.μ.app X ▷ M.A ≫ (P (T.obj X)).part.app M := P.natural _ M
  have h : T.μ.app (X ⊗ M.A) ≫ (leftOperator X M).f =
      T.map (leftOperator X M).f ≫ (leftOperator (T.obj X) M).f ≫ T.μ.app X ▷ M.A :=
    (leftLift T M).mul _
  rw [whiskerLeft_comp,whiskerLeft_comp,whiskerLeft_comp,P.image_mul_assoc,P.omega_spec,
    P.image_exchange_assoc,P.omega_spec_assoc,n,← assoc,h,assoc,assoc]

def lifting : Lifting T T P.functor where
  cell := P.exchange.hom
  unit := P.exchange_unit
  mul := P.exchange_mul

end Relative
end CatLib.HopfDouble
