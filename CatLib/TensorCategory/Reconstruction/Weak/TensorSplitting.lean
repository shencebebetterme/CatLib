/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:14:32 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Transport
public import CatLib.CategoryTheory.Monoidal.SeparableFrobenius
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # The split tensor product on all finite representations

Use the comparison equivalence to present a representation M as a fiber
F(X). The maps below identify the transported tensor product as a retract
of the tensor product of vector spaces, naturally in both modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful]

attribute [local instance] monoidalCategory
local notation "E" => equivalence k F
local notation "R" => FiniteModuleRep k (End F)
local notation "G" => Equivalence.inverse (equivalence k F)

/-- The comparison counit identifies a module with a fiber. -/
def fiberIso (M : R) : F.obj ((G).obj M) ≅ M.V :=
  (FiniteModuleRep.forget k (End F)).mapIso ((E).counitIso.app M)

omit [MonoidalCategory C] in
@[reassoc] theorem fiberIso_natural {M N : R} (f : M ⟶ N) :
    F.map ((G).map f) ≫ (fiberIso k F N).hom = (fiberIso k F M).hom ≫ f.hom :=
  congrArg (fun t => FiniteModuleRep.Hom.hom t) ((E).counitIso.hom.naturality f)

omit [MonoidalCategory C] in
@[reassoc] theorem fiberIso_inv_natural {M N : R} (f : M ⟶ N) :
    f.hom ≫ (fiberIso k F N).inv = (fiberIso k F M).inv ≫ F.map ((G).map f) :=
  congrArg (fun t => FiniteModuleRep.Hom.hom t) ((E).counitIso.inv.naturality f)

omit [MonoidalCategory C] in
@[reassoc] theorem unit_fiberIso (X : C) :
    F.map ((E).unitIso.app X).hom ≫ (fiberIso k F ((comparison k F).obj X)).hom = 𝟙 _ :=
  congrArg (fun t => FiniteModuleRep.Hom.hom t) ((E).functor_unitIso_comp X)

variable [F.LaxMonoidal] [F.OplaxMonoidal]
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The quotient map from ordinary tensors. -/
def merge (M N : R) : M.V ⊗ N.V ⟶ (M ⊗ N).V :=
  ((fiberIso k F M).inv ⊗ₘ (fiberIso k F N).inv) ≫ μ F ((G).obj M) ((G).obj N)

/-- The split inclusion into ordinary tensors. -/
def split (M N : R) : (M ⊗ N).V ⟶ M.V ⊗ N.V :=
  δ F ((G).obj M) ((G).obj N) ≫ ((fiberIso k F M).hom ⊗ₘ (fiberIso k F N).hom)

omit [F.OplaxMonoidal] in
@[reassoc] theorem merge_natural {M M' N N' : R} (f : M ⟶ M') (g : N ⟶ N') :
    (f.hom ⊗ₘ g.hom) ≫ merge k F M' N' = merge k F M N ≫ (f ⊗ₘ g).hom := by
  rw [merge, merge, ← Category.assoc, tensorHom_comp_tensorHom, fiberIso_inv_natural,
    fiberIso_inv_natural, ← tensorHom_comp_tensorHom, Category.assoc, μ_natural, Category.assoc]
  rfl

omit [F.LaxMonoidal] in
@[reassoc] theorem split_natural {M M' N N' : R} (f : M ⟶ M') (g : N ⟶ N') :
    split k F M N ≫ (f.hom ⊗ₘ g.hom) = (f ⊗ₘ g).hom ≫ split k F M' N' := by
  rw [split, split, Category.assoc, tensorHom_comp_tensorHom, ← fiberIso_natural,
    ← fiberIso_natural, ← tensorHom_comp_tensorHom, δ_natural_assoc]
  rfl

@[reassoc] theorem split_merge [IsSeparableFrobenius F] (M N : R) :
    split k F M N ≫ merge k F M N = 𝟙 _ := by
  rw [split, merge, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    Iso.hom_inv_id, id_tensorHom_id, Category.id_comp, IsSeparableFrobenius.separable]
  rfl

end CatLib.FiberEnd.Weak
