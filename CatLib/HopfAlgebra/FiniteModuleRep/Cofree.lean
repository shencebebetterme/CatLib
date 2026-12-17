/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:09:30 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The cofree representation on the field

The linear dual of the right regular module represents the dual of the
forgetful functor. There is no antipode in this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Module
universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]

/-- Dual of the right regular representation, with action by precomposition. -/
def cofree : FiniteModuleRep k H where
  V := ModuleCat.of k (Dual k H)
  finite := inferInstanceAs (FiniteDimensional k (Dual k H))
  ρ := {
    toFun a := (LinearMap.mulRight k a).dualMap
    map_zero' := by ext f x; simp
    map_one' := by ext f x; simp
    map_add' := by intros; ext f x; simp [mul_add]
    map_mul' := by intros; ext f x; simp [mul_assoc]
    commutes' := by intro r; ext f x; simp [Algebra.algebraMap_eq_smul_one] }

@[simp] theorem cofree_ρ_apply (a : H) (f : Dual k H) (x : H) :
    (show Dual k H from (cofree k H).ρ a f) x = f (x * a) := rfl

/-- Evaluation at the unit. -/
def cofreeCounit : Dual k (cofree k H).V :=
  (Dual.eval k H) 1

/-- Lift a linear functional to an intertwiner with the cofree representation. -/
def toCofree (X : FiniteModuleRep k H) (p : Dual k X.V) : X ⟶ cofree k H where
  hom := ModuleCat.ofHom {
    toFun := fun x => p.comp (X.ρ.toLinearMap.flip x)
    map_add' := by intro x y; ext a; simp
    map_smul' := by intro c x; ext a; simp }
  comm a x := by
    apply LinearMap.ext
    intro b
    change p (X.ρ b (X.ρ a x)) = p (X.ρ (b * a) x)
    rw [map_mul]
    rfl

@[simp] theorem cofreeCounit_toCofree (X : FiniteModuleRep k H) (p : Dual k X.V) (x : X.V) :
    cofreeCounit k H ((toCofree k H X p).hom.hom x) = p x := by
  change p (X.ρ 1 x) = p x
  rw [map_one]
  rfl

/-- The representing property, with both inverse laws on actual intertwiners. -/
def cofreeEquiv (X : FiniteModuleRep k H) : (X ⟶ cofree k H) ≃ Dual k X.V where
  toFun f := (cofreeCounit k H).comp f.hom.hom
  invFun := toCofree k H X
  left_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    change cofreeCounit k H (f.hom.hom (X.ρ a x)) = (show Dual k H from f.hom.hom x) a
    rw [f.comm]
    change (show Dual k H from f.hom.hom x) (1 * a) = _
    rw [one_mul]
  right_inv p := LinearMap.ext (cofreeCounit_toCofree k H X p)

end CatLib.FiniteModuleRep
