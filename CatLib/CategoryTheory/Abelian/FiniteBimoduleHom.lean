/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:41:27 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteBimodule
public import CatLib.CategoryTheory.Abelian.TensorAdjunction
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.HopfAlgebra.FiniteTakeuchi

/-! # The Hom functor of a finite bimodule (EGNO 2.5.4)

The right action of A on M acts by precomposition on left module maps
from M. This makes Hom(M,−) a left-exact endofunctor of finite A-modules.
Its left adjoint supplies tensor product with M over A.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimodule

open CategoryTheory Limits FiniteEilenbergWatts
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (M : FiniteBimodule k A) {X Y Z : FGModuleCat.{u} A}

/-- Precomposition with right multiplication gives a left A-module. -/
@[instance_reducible] def homModule (Y : FGModuleCat.{u} A) : Module A (M.V ⟶ Y) where
  smul a f := (M.action (.op a)).asHom ≫ f
  one_smul f := by
    change (M.action (.op 1)).asHom ≫ f = f
    simp
  mul_smul a b f := by
    change (M.action (.op (a * b))).asHom ≫ f =
      (M.action (.op a)).asHom ≫ (M.action (.op b)).asHom ≫ f
    simp [MulOpposite.op_mul, Category.assoc]
  smul_add a f g := Preadditive.comp_add _ _ _ (M.action (.op a)).asHom f g
  smul_zero a := comp_zero
  add_smul a b f := by
    change (M.action (.op (a + b))).asHom ≫ f = _
    rw [MulOpposite.op_add, map_add, End.add_asHom, Preadditive.add_comp]
    rfl
  zero_smul f := by
    change (M.action (.op 0)).asHom ≫ f = 0
    simp

/-- The action restricts to the usual k-linear structure on Hom. -/
theorem action_scalar_comp (t : k) (f : M.V ⟶ Y) :
    (M.action (.op (algebraMap k A t))).asHom ≫ f = t • f := by
  change (M.action (algebraMap k Aᵐᵒᵖ t)).asHom ≫ f = _
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, End.smul_asHom,
    End.one_asHom, Linear.smul_comp, Category.id_comp]

variable [FiniteDimensional k A]

/-- Hom from the bimodule as a finite left module. -/
def homObj (Y : FGModuleCat.{u} A) : FGModuleCat.{u} A := by
  letI := M.homModule Y
  have : IsScalarTower k A (M.V ⟶ Y) :=
    IsScalarTower.of_algebraMap_smul (M.action_scalar_comp (Y := Y))
  have := hom_finite k M.V Y
  have := Module.Finite.of_restrictScalars_finite k A (M.V ⟶ Y)
  exact FGModuleCat.of A (M.V ⟶ Y)

/-- Postcomposition is linear for the action by precomposition. -/
def homMap (f : X ⟶ Y) : M.homObj X ⟶ M.homObj Y :=
  FGModuleCat.ofHom (V := M.homObj X) (W := M.homObj Y)
    { toFun := fun g => (show M.V ⟶ X from g) ≫ f
      map_add' := fun g h => Preadditive.add_comp _ _ _
        (show M.V ⟶ X from g) (show M.V ⟶ X from h) f
      map_smul' := fun a g => Category.assoc (M.action (.op a)).asHom (show M.V ⟶ X from g) f }

/-- The A-module-valued Hom functor of a finite bimodule. -/
def homFunctor : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A where
  obj := M.homObj
  map := M.homMap
  map_id X := FGModuleCat.hom_ext (LinearMap.ext fun g =>
    Category.comp_id (show M.V ⟶ X from g))
  map_comp {X _ _} f g := FGModuleCat.hom_ext (LinearMap.ext fun h =>
    (Category.assoc (show M.V ⟶ X from h) f g).symm)

instance homFunctor_additive : M.homFunctor.Additive where
  map_add {X _ f g} := FGModuleCat.hom_ext (LinearMap.ext fun h =>
    Preadditive.comp_add _ _ _ (show M.V ⟶ X from h) f g)

instance homFunctor_linear : M.homFunctor.Linear k where
  map_smul {X Y} f t := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    let g : M.V ⟶ X := h
    change g ≫ (t • f) = (M.action (.op (algebraMap k A t))).asHom ≫ (g ≫ f)
    rw [Linear.comp_smul, action_scalar_comp]

/-- On underlying sets the functor is representable, hence it preserves limits. -/
instance homFunctor_preservesFiniteLimits : PreservesFiniteLimits M.homFunctor := by
  let U := forget₂ (FGModuleCat.{u} A) (ModuleCat A) ⋙ CategoryTheory.forget (ModuleCat A)
  have : PreservesFiniteLimits (M.homFunctor ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (Opposite.op M.V)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ U

/-- The left adjoint exists by the finite abelian adjoint theorem. -/
instance homFunctor_isRightAdjoint : M.homFunctor.IsRightAdjoint := by
  have := IsNoetherianRing.of_finite k A
  have := finiteAbelian_fgModuleCat k A
  exact FiniteLeftAdjoint.isRightAdjoint k M.homFunctor

/-- Evaluate at one to recover the left-linear maps from M. -/
def regularHomEquiv (Y : FGModuleCat.{u} A) :
    (regular A ⟶ M.homFunctor.obj Y) ≃ₗ[k] (M.V ⟶ Y) where
  toAddEquiv := (element (M.homFunctor.obj Y)).symm
  map_smul' t f := M.action_scalar_comp t (Y := Y) (f.hom.hom 1)

theorem regularHomEquiv_naturality (f : regular A ⟶ M.homFunctor.obj X) (g : X ⟶ Y) :
    M.regularHomEquiv Y (f ≫ M.homFunctor.map g) = M.regularHomEquiv X f ≫ g := rfl

theorem regularHomEquiv_balance (a : Aᵐᵒᵖ) (f : regular A ⟶ M.homFunctor.obj Y) :
    M.regularHomEquiv Y ((regularEnd A a).asHom ≫ f) =
      (M.action a).asHom ≫ M.regularHomEquiv Y f := by
  let E := element (M.homFunctor.obj Y)
  obtain ⟨x, rfl⟩ := E.surjective f
  have ha : (regularEnd A a).asHom ≫ E x = E (a.unop • x) :=
    regularEnd_comp (M.homFunctor.obj Y) x a.unop
  rw [ha]
  change E.symm (E (a.unop • x)) = (M.action a).asHom ≫ (show M.V ⟶ Y from E.symm (E x))
  rw [E.symm_apply_apply, E.symm_apply_apply]
  rfl

end CatLib.FiniteBimodule
