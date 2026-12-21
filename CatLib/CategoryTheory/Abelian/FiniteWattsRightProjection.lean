/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:25:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsVector

/-! # Applying a right-linear functional on the first factor of a balanced tensor -/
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
variable [FiniteDimensional k R] [IsNoetherianRing R] (M N : FiniteBimodule k R)
local notation "U" => moduleFiber k R

attribute [local instance] rightModule

omit [FiniteDimensional k R] [IsNoetherianRing R] in
theorem central (a : k) (x : M.V) :
    algebraMap k Rᵐᵒᵖ a • x = (algebraMap k R a) • x := by
  change (M.action _).asHom.hom.hom x = _
  rw [M.action.commutes,Algebra.algebraMap_eq_smul_one]
  exact (algebraMap_smul R a x).symm

omit [IsNoetherianRing R] in
theorem right_finite : Module.Finite Rᵐᵒᵖ M.V := by
  let : Module k M.V := Module.compHom M.V (algebraMap k R)
  let : IsScalarTower k Rᵐᵒᵖ M.V := IsScalarTower.of_algebraMap_smul (fun a x => central M a x)
  let : Module.Finite k M.V := moduleFiber_obj_finite k R M.V
  exact Module.Finite.of_restrictScalars_finite k Rᵐᵒᵖ _

variable (f : M.V →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ)

def vectorEval : N.V →+ ((U).obj M.V ⟶ (U).obj N.V) where
  toFun y := ModuleCat.ofHom {
    toFun x := (f x).unop • y
    map_add' x z := by rw [map_add,MulOpposite.unop_add,add_smul]
    map_smul' a x := by
      change (f (algebraMap k R a • x)).unop • y = algebraMap k R a • ((f x).unop • y)
      rw [← central,map_smul,smul_eq_mul,MulOpposite.unop_mul,← mul_smul,Algebra.commutes]
      rfl }
  map_zero' := ModuleCat.hom_ext (LinearMap.ext fun _ => smul_zero _)
  map_add' y z := ModuleCat.hom_ext (LinearMap.ext fun _ => smul_add _ y z)

theorem right_projection : ∃ g : (M ⊗ N).V →ₗ[Rᵐᵒᵖ] N.V,
    ∀ x y, g (pair M N x y) = (f x).unop • y := by
  have b (a : R) (y : N.V) : vectorEval M N f (a • y) =
      (U).map (M.action (op a)).asHom ≫ vectorEval M N f y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change M.V at x
    change (f x).unop • a • y = (f (op a • (x : M.V))).unop • y
    rw [map_smul,smul_eq_mul,MulOpposite.unop_mul,unop_op,mul_smul]
  obtain ⟨g,e⟩ := vector_desc M N (vectorEval M N f) b
  let d : (M ⊗ N).V →+ N.V := g.hom.toAddMonoidHom
  have w (x : M.V) (y : N.V) : d (pair M N x y) = (f x).unop • y :=
    congrArg (fun q : (U).obj M.V ⟶ (U).obj N.V => q.hom x) (e y)
  have lin (r : Rᵐᵒᵖ) (z : (M ⊗ N).V) : d (r • z) = r • d z := by
    let a := ((M ⊗ N).action r).asHom.hom.hom.toAddMonoidHom
    let p := (N.action r).asHom.hom.hom.toAddMonoidHom
    apply DFunLike.congr_fun (f := d.comp a) (g := p.comp d) _ z
    apply pair_ext_add
    intro x y
    have h : a (pair M N x y) = pair M N x (p y) := by
      change _ = pair M N x ((N.action r).asHom.hom.hom y)
      conv => rhs; rw [pair,relativePair_action]
      rfl
    rw [AddMonoidHom.comp_apply,h,w,AddMonoidHom.comp_apply,w]
    exact (map_smul (N.action r).asHom.hom.hom (f x).unop y).symm
  exact ⟨{ d with map_smul' := lin },w⟩

end CatLib.FiniteEilenbergWatts
