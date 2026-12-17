/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:58:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLength
public import CatLib.Models.FiniteVectorSpaces
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Matrix coefficients and the dual of the coend (EGNO §1.10)

We use Mathlib's coend to impose the relations in (1.9). A functional
on this coend is precisely a family of endomorphisms of the fibers which
is natural in the source object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- The first assertion of EGNO 1.10.1 holds with any locally finite target. -/
theorem LocallyFinite.of_faithful_exact (k : Type*) [Field k] {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [LocallyFinite k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : LocallyFinite k C where
  hom_finite _ _ := FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective
  finite_length := HasFiniteLength.of_faithful_exact k F

namespace MatrixCoefficient

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)

/-- The two variables in the space of matrix coefficients, before imposing
the relation that a map can move from the vector to the covector. -/
def bifunctor : Cᵒᵖ ⥤ C ⥤ ModuleCat.{u} k where
  obj X := {
    obj Y := ModuleCat.of k (Dual k (F.obj X.unop) ⊗[k] F.obj Y)
    map f := ModuleCat.ofHom (TensorProduct.map LinearMap.id (F.map f).hom)
    map_id Y := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ y
      simp
    map_comp f g := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ y
      simp }
  map f := {
    app Y := ModuleCat.ofHom (TensorProduct.map (F.map f.unop).hom.dualMap LinearMap.id)
    naturality _ _ g := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ y
      rfl }
  map_id X := by
    apply NatTrans.ext
    funext Y
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ y
    simp
  map_comp f g := by
    apply NatTrans.ext
    funext Y
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ y
    simp
    rfl

variable [HasCoend (bifunctor F)]

/-- The vector space of matrix coefficients (1.9). -/
abbrev Coend := coend (bifunctor F)

/-- A pure coefficient of the fiber at X. -/
def coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) : Coend F :=
  (coend.ι (bifunctor F) X).hom (φ ⊗ₜ[k] x)

/-- The defining relation of EGNO (1.9). -/
theorem relation {X Y : C} (f : X ⟶ Y) (φ : Dual k (F.obj Y)) (x : F.obj X) :
    coeff F X ((F.map f).hom.dualMap φ) x = coeff F Y φ ((F.map f).hom x) :=
  congrArg (fun p => p.hom (φ ⊗ₜ[k] x)) (coend.condition (bifunctor F) f)

/-- Pure matrix coefficients detect all linear maps out of the coend. -/
theorem linear_ext {W : Type u} [AddCommGroup W] [Module k W]
    {g h : Coend F →ₗ[k] W} (eq : ∀ X φ x, g (coeff F X φ x) = h (coeff F X φ x)) :
    g = h := by
  suffices ModuleCat.ofHom g = ModuleCat.ofHom h from congrArg (fun a => a.hom) this
  apply coend.hom_ext
  intro X
  apply ModuleCat.hom_ext
  exact TensorProduct.ext' (eq X)

variable {F}

/-- Evaluate a natural endomorphism against a covector on one fiber. -/
def contraction (a : CategoryTheory.End F) (X : C) :
    (bifunctor F |>.obj (op X)).obj X ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom (TensorProduct.lift (a.asHom.app X).hom.dualMap)

variable (F)

/-- Evaluation of natural endomorphisms descends along the coend relations. -/
def evaluate (a : CategoryTheory.End F) : Dual k (Coend F) :=
  (coend.desc (F := bifunctor F) (contraction a) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ x
    exact congrArg (fun p : F.obj X ⟶ F.obj Y => φ (p.hom x)) (a.asHom.naturality f).symm)).hom

@[simp] theorem evaluate_coeff (a : CategoryTheory.End F) (X : C)
    (φ : Dual k (F.obj X)) (x : F.obj X) :
    evaluate F a (coeff F X φ x) = φ ((a.asHom.app X).hom x) := by
  unfold evaluate coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_desc]
  rfl

variable [∀ X, FiniteDimensional k (F.obj X)]

/-- Recover the endomorphism of one fiber by reflexivity. -/
def recover (l : Dual k (Coend F)) (X : C) : F.obj X ⟶ F.obj X :=
  ModuleCat.ofHom ((Module.evalEquiv k (F.obj X)).symm.toLinearMap.comp
    (TensorProduct.curry (l.comp (coend.ι (bifunctor F) X).hom)).flip)

theorem recover_apply (l : Dual k (Coend F)) (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    φ ((recover F l X).hom x) = l (coeff F X φ x) :=
  Module.apply_evalEquiv_symm_apply _ _ _ _

/-- The coefficient relation becomes naturality under finite-dimensional duality. -/
def recoverEnd (l : Dual k (Coend F)) : CategoryTheory.End F :=
  .of {
    app := recover F l
    naturality X Y f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (Module.evalEquiv k (F.obj Y)).injective
      apply LinearMap.ext
      intro φ
      change φ ((recover F l Y).hom ((F.map f).hom x)) =
        (F.map f).hom.dualMap φ ((recover F l X).hom x)
      rw [recover_apply, recover_apply, relation] }

/-- The algebraic dual of (1.9) is the space of natural endomorphisms of F. -/
def endEquivDual : CategoryTheory.End F ≃ₗ[k] Dual k (Coend F) where
  toFun := evaluate F
  invFun := recoverEnd F
  left_inv a := by
    apply CategoryTheory.End.ext
    apply NatTrans.ext
    funext X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv k (F.obj X)).injective
    apply LinearMap.ext
    intro φ
    change φ ((recover F (evaluate F a) X).hom x) = _
    rw [recover_apply, evaluate_coeff]
    rfl
  right_inv l := by
    apply linear_ext F
    intro X φ x
    rw [evaluate_coeff]
    exact recover_apply F l X φ x
  map_add' a b := by
    apply linear_ext F
    intro X φ x
    rw [LinearMap.add_apply, evaluate_coeff, evaluate_coeff, evaluate_coeff]
    exact map_add φ _ _
  map_smul' r a := by
    apply linear_ext F
    intro X φ x
    rw [LinearMap.smul_apply, evaluate_coeff, evaluate_coeff]
    exact map_smul φ r _

end MatrixCoefficient
end CatLib
