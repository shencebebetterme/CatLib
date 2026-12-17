/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:43:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Heisenberg.DualAlgebra
public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-! # The internal end of the ground field (EGNO 7.9.11)

In the action of representations on finite-dimensional vector spaces, a
map to the dual gives a functional by evaluation at the algebra unit.
Its inverse sends a functional `p` on `X` to `x ↦ (h ↦ p(h • x))`.
This identifies the composition of internal endomorphisms with convolution.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped TensorProduct MonObj
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

/-- The ordinary action of representations on finite-dimensional vector
spaces, obtained by restricting the action along the forgetful functor. -/
@[instance_reducible] def vecAction :
    MonoidalLeftAction (FiniteModuleRep k H) (FGModuleCat.{u} k) := by
  letI := TensorFunctor.leftAction (forget k H)
  apply fullSubcategoryAction (C := FiniteModuleRep k H) (ModuleCat.isFG k)
  intro X V hV
  have : FiniteDimensional k V := hV
  exact Module.Finite.tensorProduct k X.V V

variable [FiniteDimensional k H]
local notation "A" => dualAlgebra k H
local notation "K" => 𝟙_ (FGModuleCat k)

/-- The orbit map paired with a functional. -/
def dualLiftMap (X : FiniteModuleRep k H) (p : Module.Dual k X.V) :
    X.V →ₗ[k] (A).V :=
  (dualEquiv k H).symm.toLinearMap ∘ₗ ((LinearMap.llcomp k X.V X.V k p) ∘ₗ X.ρ.toLinearMap).flip

theorem dualLiftMap_apply (X : FiniteModuleRep k H) (p : Module.Dual k X.V) (x : X.V) (h : H) :
    dualEquiv k H (dualLiftMap k H X p x) h = p (X.ρ h x) :=
  LinearMap.congr_fun ((dualEquiv k H).apply_symm_apply (p ∘ₗ X.eval x)) h

/-- Coinduce a functional by evaluating it on all translates of a vector. -/
def dualLift (X : FiniteModuleRep k H) (p : Module.Dual k X.V) : X ⟶ A where
  hom := ModuleCat.ofHom (dualLiftMap k H X p)
  comm h x := by
    apply (dualEquiv k H).injective
    rw [dualEquiv_action]
    ext a
    change dualEquiv k H (dualLiftMap k H X p (X.ρ h x)) a =
      dualEquiv k H (dualLiftMap k H X p x) (a * h)
    rw [dualLiftMap_apply, dualLiftMap_apply, map_mul, Module.End.mul_apply]

theorem dualEquiv_dualLift (X : FiniteModuleRep k H) (p : Module.Dual k X.V) (x : X.V) (h : H) :
    dualEquiv k H ((dualLift k H X p).hom.hom x) h = p (X.ρ h x) :=
  dualLiftMap_apply k H X p x h

/-- Frobenius reciprocity at the trivial vector space. -/
def dualHomEquiv (X : FiniteModuleRep k H) : (X ⟶ A) ≃ Module.Dual k X.V where
  toFun f := (LinearMap.applyₗ (R := k) (1 : H)) ∘ₗ (dualEquiv k H).toLinearMap ∘ₗ f.hom.hom
  invFun := dualLift k H X
  left_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    ext x
    apply (dualEquiv k H).injective
    ext a
    rw [dualEquiv_dualLift]
    change dualEquiv k H (f.hom.hom (X.ρ a x)) 1 = _
    rw [f.comm, dualEquiv_action, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul]
  right_inv p := by
    ext x
    change dualEquiv k H ((dualLift k H X p).hom.hom x) 1 = _
    rw [dualEquiv_dualLift, map_one, Module.End.one_apply]

theorem dualHomEquiv_apply (X : FiniteModuleRep k H) (f : X ⟶ A) (x : X.V) :
    dualHomEquiv k H X f x = dualEquiv k H (f.hom.hom x) 1 := rfl

attribute [local instance] vecAction

/-- Evaluation at `1 ∈ H` realizes the internal Hom `[k,k]` in `Rep(H)`. -/
def dualInternalHom : ModuleInternalHom (FiniteModuleRep k H) K K A where
  homEquiv {X} := {
    toFun f := (ModuleCat.isFG k).homMk
      ((ρ_ X.V).hom ≫ ModuleCat.ofHom (dualHomEquiv k H X f))
    invFun g := (dualHomEquiv k H X).symm (((ρ_ X.V).inv ≫ g.hom).hom)
    left_inv f := by
      apply (dualHomEquiv k H X).injective
      rw [Equiv.apply_symm_apply]
      change ((ρ_ X.V).inv ≫ (ρ_ X.V).hom ≫ ModuleCat.ofHom _).hom = _
      rw [Iso.inv_hom_id_assoc]
      rfl
    right_inv g := by
      dsimp only
      rw [Equiv.apply_symm_apply]
      apply (ModuleCat.isFG k).hom_ext
      change (ρ_ X.V).hom ≫ (ρ_ X.V).inv ≫ g.hom = _
      rw [Iso.hom_inv_id_assoc] }
  homEquiv_comp {X Y} f g := by
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun (x : X.V) (r : k) => ?_
    change dualHomEquiv k H X (f ≫ g) (r • x) = dualHomEquiv k H Y g (r • f.hom.hom x)
    rw [map_smul, map_smul]
    rfl

/-- At the universal morphism, evaluation sends `φ ⊗ r` to `r φ(1)`. -/
theorem dualInternalHom_eval (x : (A).V) (r : k) :
    (dualInternalHom k H).eval.hom.hom (x ⊗ₜ[k] r) = r * dualEquiv k H x 1 := by
  change dualHomEquiv k H A (𝟙 _) (r • x) = _
  rw [map_smul]
  rfl

/-- Under this representing bijection, composition is exactly convolution.
It suffices to evaluate at the unit, whose coproduct is `1 ⊗ 1`. -/
theorem dualInternalHom_composition :
    composition (dualInternalHom k H) (dualInternalHom k H) (dualInternalHom k H) = μ[A] := by
  let e := dualInternalHom k H
  apply e.homEquiv.injective
  change e.homEquiv (e.homEquiv.symm _) = _
  rw [Equiv.apply_symm_apply]
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext_threefold fun (x y : (A).V) (r : k) => ?_
  change dualHomEquiv k H A (𝟙 _) ((dualHomEquiv k H A (𝟙 _)) (r • y) • x) =
    dualHomEquiv k H (A ⊗ A) μ[A] (r • (x ⊗ₜ[k] y))
  rw [map_smul, map_smul, map_smul, dualHomEquiv_apply, dualHomEquiv_apply,
    dualHomEquiv_apply, dualEquiv_mul]
  change r * dualEquiv k H y 1 * dualEquiv k H x 1 =
    r * (WithConv.toConv (dualEquiv k H x) * WithConv.toConv (dualEquiv k H y)) (1 : H)
  rw [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  change r * dualEquiv k H y 1 * dualEquiv k H x 1 = r * (dualEquiv k H x 1 * dualEquiv k H y 1)
  ring

/-- EGNO 7.9.11. The algebra defined by internal composition is the
convolution algebra of the dual with the right-translation action. -/
theorem dualInternalHom_endAlgebra :
    endAlgebra (dualInternalHom k H) = Mon.mk A := by
  have eq : (endAlgebra (dualInternalHom k H)).mon = dualMonObj k H :=
    MonObj.ext _ _ (dualInternalHom_composition k H)
  exact congrArg (fun m : MonObj A => @Mon.mk _ _ _ A m) eq

end CatLib.FiniteModuleRep
