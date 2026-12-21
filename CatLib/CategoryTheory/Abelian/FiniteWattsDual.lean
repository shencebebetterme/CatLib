/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:19:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsAssociator
public import Mathlib.Algebra.Module.Projective

/-! # Projectivity from a finite dual basis over an arbitrary ring -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open scoped ModuleCat
open MulOpposite
variable {k R : Type u} [Field k] [Ring R] [Algebra k R]

section
variable {M : Type u} [AddCommGroup M] [Module R M]

def line (x : M) : R →ₗ[R] M where
  toFun r := r • x
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

theorem dual_basis {ι : Type*} (l : List ι) (x : ι → M) (f : ι → M →ₗ[R] R)
    (h : ∀ m : M, (l.map fun i => f i m • x i).sum = m) :
    Module.Projective R M := by
  apply Module.Projective.of_lifting_property
  intro N P _ _ _ _ g b s
  choose y e using fun i => s (b (x i))
  refine ⟨(l.map fun i => (line (y i)).comp (f i)).sum,?_⟩
  ext m
  rw [LinearMap.comp_apply]
  conv => rhs; rw [← h m]
  clear h
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.comp_apply,
      map_add,ih]
    change g (f i m • y i) + _ = _
    rw [map_smul,e,map_smul]

end

@[instance_reducible] def rightModule (M : FiniteBimodule k R) : Module Rᵐᵒᵖ M.V where
  smul r x := (M.action r).asHom.hom.hom x
  one_smul x := by change (M.action (1)).asHom.hom.hom x = _; rw [map_one]; rfl
  mul_smul a b x := by change (M.action (a*b)).asHom.hom.hom x = _; rw [map_mul]; rfl
  add_smul a b x := by change (M.action (a+b)).asHom.hom.hom x = _; rw [map_add]; rfl
  zero_smul x := by change (M.action (0)).asHom.hom.hom x = _; rw [map_zero]; rfl
  smul_add r x y := map_add (M.action r).asHom.hom.hom x y
  smul_zero r := map_zero (M.action r).asHom.hom.hom

def Biproj (M : FiniteBimodule k R) : Prop :=
  letI := rightModule M
  Module.Projective R M.V ∧ Module.Projective Rᵐᵒᵖ M.V

variable [FiniteDimensional k R] [IsNoetherianRing R] (M N : FiniteBimodule k R)
local notation "J" => 𝟙_ (FiniteBimodule k R)

def pairAdd (x : M.V) : N.V →+ (M ⊗ N).V where
  toFun y := pair M N x y
  map_zero' := by rw [pair,map_zero]; rfl
  map_add' y z := by unfold pair; rw [map_add]; rfl

theorem unit_l (a : R) (x : M.V) :
    (λ_ M).hom.hom.hom.hom (pair (J) M a x) = a • x := by
  have e : (a : (J).V) = a • baseOne (k := k) (R := R) := (mul_one a).symm
  conv => lhs; rw [e,pair,map_smul,map_smul,← pair,left_pair]

theorem unit_r (a : R) (x : M.V) :
    (ρ_ M).hom.hom.hom.hom (pair M (J) x a) = (M.action (op a)).asHom.hom.hom x := by
  have e : (a : (J).V) = a • baseOne (k := k) (R := R) := (mul_one a).symm
  have w : pair M (J) x a = pair M (J) ((M.action (op a)).asHom.hom.hom x) baseOne := by
    conv => lhs; rw [e,pair,relativePair_balance]
    rfl
  rw [w,right_pair]

end CatLib.FiniteEilenbergWatts
