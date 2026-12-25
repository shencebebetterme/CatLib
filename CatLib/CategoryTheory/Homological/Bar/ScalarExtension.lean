/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:57:40 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-! # Induction from a commutative ring to any algebra

The enveloping algebra need not be commutative. The free relative
module on `V` is the tensor product `R ⊗[k] V` with its left action.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

abbrev ground : ModuleCat.{u} R ⥤ ModuleCat.{u} k := ModuleCat.restrictScalars (algebraMap k R)
local notation "U" => ground k R

/-- Extension of scalars along the structure homomorphism. -/
def induce : ModuleCat.{u} k ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (R ⊗[k] X)
  map f := ModuleCat.ofHom (f.hom.baseChange R)
  map_id _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    rfl

variable {k R} {X : ModuleCat.{u} k} {Y : ModuleCat.{u} R}

/-- Extend a linear map by the module action. -/
def extend (f : X ⟶ (U).obj Y) : (induce k R).obj X ⟶ Y :=
  ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton R (X →ₗ[k] Y) f.hom))

theorem extend_tmul (f : X ⟶ (U).obj Y) (r : R) (x : X) :
    (extend f).hom (r ⊗ₜ[k] x) = r • (show Y from f.hom x) := rfl

/-- Restrict to tensors with first entry one. -/
def restrict (g : (induce k R).obj X ⟶ Y) : X ⟶ (U).obj Y :=
  ModuleCat.ofHom (((show R ⊗[k] X →ₗ[R] Y from g.hom).restrictScalars k).comp (TensorProduct.mk k R X 1))

variable (k R)

def homEquiv (X : ModuleCat.{u} k) (Y : ModuleCat.{u} R) :
    ((induce k R).obj X ⟶ Y) ≃ (X ⟶ (U).obj Y) where
  toFun := restrict
  invFun := extend
  left_inv g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    change r • g.hom (1 ⊗ₜ[k] x) = g.hom (r ⊗ₜ[k] x)
    rw [← map_smul]
    exact congrArg g.hom (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  right_inv f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (1 : R) • (show Y from f.hom x) = _
    exact one_smul _ _)

def adjunction : induce k R ⊣ (U) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv k R
      homEquiv_naturality_left_symm := by
        intro X X' Y f g
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.ext
        intro r x
        rfl
      homEquiv_naturality_right := by intros; rfl }

theorem induce_map {X X' : ModuleCat.{u} k} (f : X ⟶ X') (r : R) (x : X) :
    ((induce k R).map f).hom (r ⊗ₜ[k] x) = r ⊗ₜ[k] f.hom x := rfl

theorem counit (Y : ModuleCat.{u} R) (r : R) (x : Y) :
    ((adjunction k R).counit.app Y).hom (r ⊗ₜ[k] (show (U).obj Y from x)) = r • x :=
  rfl

theorem unit (X : ModuleCat.{u} k) (x : X) :
    ((adjunction k R).unit.app X).hom x = (1 : R) ⊗ₜ[k] x := rfl

/-- Restriction after induction gives the ordinary tensor product, even
though the two module structures are constructed in different ways. -/
def underlying (X : ModuleCat.{u} k) : R ⊗[k] X ≃ₗ[k] (U).obj ((induce k R).obj X) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change r • x = algebraMap k R r • x
    exact (IsScalarTower.algebraMap_smul R r x).symm

theorem induced_projective (X : ModuleCat.{u} k) [Projective X] :
    Projective ((induce k R).obj X) := by
  let := ModuleCat.projective_of_module_projective X
  refine @ModuleCat.projective_of_categoryTheory_projective _ _ _ ?_
  exact inferInstanceAs (Module.Projective R (R ⊗[k] X))

theorem underlying_projective [Module.Projective k R] (X : ModuleCat.{u} k) [Projective X] :
    Projective ((U).obj ((induce k R).obj X)) := by
  let := ModuleCat.projective_of_module_projective X
  let : Module.Projective k (R ⊗[k] X) := inferInstance
  exact @ModuleCat.projective_of_categoryTheory_projective _ _ _
    (Module.Projective.of_equiv' (underlying k R X))

end CatLib.ScalarExtension
