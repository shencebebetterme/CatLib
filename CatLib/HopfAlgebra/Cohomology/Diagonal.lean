/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.Algebra
public import CatLib.HopfAlgebra.Representation.Properties

/-! # Diagonal tensor products and precomposition of extension classes

These abbreviations let module computations use the transported monoidal
structure, including its functoriality, linearity, exactness and unitors.
-/

@[expose] public section
noncomputable section
open CategoryTheory Abelian MonoidalCategory
open scoped ModuleCat TensorProduct
namespace CatLib
namespace YonedaAlgebra
variable {C : Type*} [Category* C] [Abelian C] [HasExt C]

theorem of_comp_congr {X Z : C} {p q n n' : ℕ} (f : Ext X Z p) (g : Ext Z X q)
    (h : p + q = n) (h' : p + q = n') :
    of n (f.comp g h) = of n' (f.comp g h') := by
  subst h h'
  rfl

variable (k : Type*) [CommRing k] [Linear k C]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {X : C}
    {φ ψ : YonedaAlgebra X →ₐ[k] A}
    (h : ∀ (n : ℕ) (f : Ext X X n), φ (of n f) = ψ (of n f)) : φ = ψ := by
  refine AlgHom.ext fun x => ?_
  induction x using YonedaAlgebra.induction_on with
  | zero => rw [map_zero, map_zero]
  | of' n f => exact h n f
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end YonedaAlgebra

namespace HopfCohomology
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C} {M : Type*}
  [AddCommMonoid M]

/-- The additive map out of the Yoneda algebra given in each degree. -/
def yonedaLift (f : ∀ n, Ext X X n →+ M) : YonedaAlgebra X →+ M :=
  DirectSum.toAddMonoid f

/-- The value of the lift in one degree. -/
theorem yonedaLift_of (f : ∀ n, Ext X X n →+ M) (n : ℕ) (x : Ext X X n) :
    yonedaLift f (YonedaAlgebra.of n x) = f n x :=
  DirectSum.toAddMonoid_of f n x

/-- A degree is included injectively in the Yoneda algebra. -/
theorem yoneda_of_injective (n : ℕ) :
    Function.Injective (YonedaAlgebra.of (X := X) n) :=
  DirectSum.of_injective n

open ModuleRep
set_option backward.isDefEq.respectTransparency false
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

abbrev moduleRep (M : ModuleCat.{u} H) : H →ₐ[k] Module.End k M :=
  Algebra.lsmul k k M

abbrev tensorRightFunctor (k : Type u) [Field k] {H : Type u} [Ring H] [Bialgebra k H]
    (M : ModuleCat.{u} H) : ModuleCat.{u} H ⥤ ModuleCat.{u} H :=
  tensorRight (C := Diagonal k H) M

instance (M : ModuleCat.{u} H) : (tensorRightFunctor k M).Additive :=
  inferInstanceAs (tensorRight (C := Diagonal k H) M).Additive
instance (M : ModuleCat.{u} H) : (tensorRightFunctor k M).Linear k :=
  inferInstanceAs ((tensorRight (C := Diagonal k H) M).Linear k)
instance (M : ModuleCat.{u} H) : Limits.PreservesFiniteLimits (tensorRightFunctor k M) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (tensorRight (C := Diagonal k H) M))
instance (M : ModuleCat.{u} H) : Limits.PreservesFiniteColimits (tensorRightFunctor k M) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (tensorRight (C := Diagonal k H) M))

variable (k) in
abbrev tensorObj (N M : ModuleCat.{u} H) : ModuleCat.{u} H :=
  (tensorRightFunctor k M).obj N

variable (k) in
abbrev TensorCarrier (N M : ModuleCat.{u} H) : Type u := tensorObj k N M

abbrev rTensorHom {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) :
    N ⊗[k] M →ₗ[k] N' ⊗[k] M :=
  (f.hom.restrictScalars k).rTensor M

abbrev tensorMap {N N' : ModuleCat.{u} H} (f : N ⟶ N') (M : ModuleCat.{u} H) :
    tensorObj k N M ⟶ tensorObj k N' M :=
  (tensorRightFunctor k M).map f

variable (k) in
abbrev tensorLeftMap (N : ModuleCat.{u} H) {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorObj k N M ⟶ tensorObj k N M' :=
  (tensorLeft (C := Diagonal k H) N).map g

variable (k) in
abbrev tensorLeftNatTrans {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorRightFunctor k M ⟶ tensorRightFunctor k M' :=
  (curriedTensor (Diagonal k H)).flip.map g

theorem tensorRep_algebraMap (N M : ModuleCat.{u} H) (r : k) :
    Hopf.tensorRep (moduleRep (k := k) N) (moduleRep M) (algebraMap k H r) =
      r • LinearMap.id := by
  rw [AlgHom.commutes]
  rfl

variable (k H) in
abbrev trivialModuleEquiv : trivial k H ≃ₗ[k] k :=
  (Functor.Monoidal.εIso (Diagonal.forget k H)).symm.toLinearEquiv

theorem trivialModuleEquiv_smul (a : H) (c : trivial k H) :
    trivialModuleEquiv k H (a • c) = Coalgebra.counit (R := k) a * trivialModuleEquiv k H c :=
  rfl

variable (k) in
abbrev trivialTensorIso (M : ModuleCat.{u} H) :
    (tensorRightFunctor k M).obj (trivial k H) ≅ M :=
  leftUnitor (C := Diagonal k H) M

theorem tensorLeftMap_comp_trivialTensorIso {M M' : ModuleCat.{u} H} (g : M ⟶ M') :
    tensorLeftMap k (trivial k H) g ≫ (trivialTensorIso k M').hom =
      (trivialTensorIso k M).hom ≫ g :=
  leftUnitor_naturality (C := Diagonal k H) g

theorem mapComponent_comp_comm {i j : ℕ} {M N : ModuleCat.{u} H}
    (a : Ext (trivial k H) (trivial k H) i) (v : Ext M N j) :
    (YonedaAlgebra.mapComponent k (tensorRightFunctor k M) (trivialTensorIso k M) i a).comp v rfl =
      (-1 : k) ^ (i * j) • v.comp
        (YonedaAlgebra.mapComponent k (tensorRightFunctor k N) (trivialTensorIso k N) i a)
          (add_comm j i) :=
  YonedaAlgebra.action_comp k (C := Diagonal k H) a v

theorem mapComponent_trivialModule {i : ℕ}
    (a : Ext (trivial k H) (trivial k H) i) :
    YonedaAlgebra.mapComponent k (tensorRightFunctor k (trivial k H))
      (trivialTensorIso k (trivial k H)) i a = a := by
  let C := Diagonal k H
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp (C := C) a (rightUnitorNatIso C).hom
  rw [Ext.id_mapExactFunctor] at h
  rw [YonedaAlgebra.mapComponent_apply, show trivialTensorIso k (trivial k H) =
    (ρ_ (𝟙_ C)) from Iso.ext unitors_equal]
  change (Ext.mk₀ (ρ_ (𝟙_ C)).inv).comp
    ((a.mapExactFunctor (tensorUnitRight C)).comp
      (Ext.mk₀ ((rightUnitorNatIso C).hom.app _)) _) _ = _
  rw [h, Ext.mk₀_comp_mk₀_assoc]
  simp

end HopfCohomology
end CatLib
