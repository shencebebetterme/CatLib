/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:27:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsRightProjection

/-! # Projectivity on both sides is closed under relative tensor product -/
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

section
omit [IsNoetherianRing R]
variable {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]

theorem projective_sum [Module.Projective R P] {n : ℕ}
    (a : Fin n → Q →ₗ[R] P) (b : Fin n → P →ₗ[R] Q)
    (e : ∀ x, ∑ i, b i (a i x) = x) : Module.Projective R Q := by
  apply Module.Projective.of_lifting_property
  intro X Y _ _ _ _ g f s
  choose v w using fun i => Module.projective_lifting_property g (f.comp (b i)) s
  refine ⟨∑ i, (v i).comp (a i),?_⟩
  ext x
  have h (i) (u : P) : g (v i u) = f (b i u) := DFunLike.congr_fun (w i) u
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum,h]
  rw [← map_sum,e]

theorem projective_basis [Module.Projective R P] [Module.Finite R P] :
    ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → P →ₗ[R] R), ∀ p, ∑ i, f i p • x i = p := by
  obtain ⟨n,v,h⟩ := Module.Finite.exists_fin' R P
  obtain ⟨g,e⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let b := Pi.basisFun R (Fin n)
  refine ⟨n,fun i => v (b i),fun i => (b.coord i).comp g,fun p => ?_⟩
  have w := congrArg v (b.sum_repr (g p))
  rw [map_sum] at w
  simp only [map_smul] at w
  exact w.trans (DFunLike.congr_fun e p)

end

theorem left_projection (f : N.V →ₗ[R] R) :
    ∃ g : (M ⊗ N).V →ₗ[R] M.V, ∀ x y, g (pair M N x y) = op (f y) • x := by
  let J := 𝟙_ (FiniteBimodule k R)
  let q : N.V ⟶ J.V := FGModuleCat.ofHom f
  let a := (tensorObjIso M N).inv ≫ (run M).map q ≫ (tensorObjIso M J).hom ≫ (ρ_ M).hom.hom
  refine ⟨a.hom.hom,fun x y => ?_⟩
  have w : relativePair M N y ≫ a = relativePair M J (f y) ≫ (ρ_ M).hom.hom := by
    unfold a
    rw [relativePair_eq,assoc,Iso.hom_inv_id_assoc,tensorIncl_naturality_assoc,relativePair_eq,assoc]
    rfl
  exact (congrArg (fun g : M.V ⟶ M.V => g.hom.hom x) w).trans (unit_r M (f y) x)

def pairRightLinear (x : M.V) : N.V →ₗ[Rᵐᵒᵖ] (M ⊗ N).V where
  __ := pairAdd M N x
  map_smul' a y := by
    change pair M N x ((N.action a).asHom.hom.hom y) = _
    rw [pair,relativePair_action]
    rfl

theorem pair_balance (x : M.V) (y : N.V) (a : R) :
    pair M N (op a • x) y = pair M N x (a • y) := by
  rw [pair,pair,relativePair_balance]
  rfl

theorem tensor_left [Module.Projective R M.V] [Module.Projective R N.V] :
    Module.Projective R (M ⊗ N).V := by
  obtain ⟨n,y,f,e⟩ := projective_basis (R := R) (P := N.V)
  choose g w using fun i => left_projection M N (f i)
  let b (i : Fin n) := (relativePair M N (y i)).hom.hom
  apply projective_sum g b
  intro z
  have t : (∑ i, (b i).comp (g i)).toAddMonoidHom = AddMonoidHom.id (M ⊗ N).V := by
    apply pair_ext_add
    intro x u
    change (∑ i, (b i).comp (g i)) (pair M N x u) = pair M N x u
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply,w]
    change ∑ i, pair M N (op (f i u) • x) (y i) = pairAdd M N x u
    simp only [pair_balance]
    exact (map_sum (pairAdd M N x) _ _).symm.trans (congrArg (pairAdd M N x) (e u))
  simpa only [LinearMap.toAddMonoidHom_coe,LinearMap.sum_apply,LinearMap.comp_apply,
    AddMonoidHom.id_apply] using DFunLike.congr_fun t z

theorem tensor_right [Module.Projective Rᵐᵒᵖ M.V] [Module.Projective Rᵐᵒᵖ N.V] :
    Module.Projective Rᵐᵒᵖ (M ⊗ N).V := by
  let := right_finite M
  obtain ⟨n,x,f,e⟩ := projective_basis (R := Rᵐᵒᵖ) (P := M.V)
  choose g w using fun i => right_projection M N (f i)
  let b (i : Fin n) := pairRightLinear M N (x i)
  apply projective_sum g b
  intro z
  have t : (∑ i, (b i).comp (g i)).toAddMonoidHom = AddMonoidHom.id (M ⊗ N).V := by
    apply pair_ext_add
    intro u y
    change (∑ i, (b i).comp (g i)) (pair M N u y) = pair M N u y
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply,w]
    change ∑ i, pair M N (x i) ((f i u).unop • y) = pair M N u y
    simp only [← pair_balance,op_unop]
    let d := (relativePair M N y).hom.hom
    exact (map_sum d _ _).symm.trans (congrArg d (e u))
  simpa only [LinearMap.toAddMonoidHom_coe,LinearMap.sum_apply,LinearMap.comp_apply,
    AddMonoidHom.id_apply] using DFunLike.congr_fun t z

def projectives (k R : Type u) [Field k] [Ring R] [Algebra k R] :
    ObjectProperty (FiniteBimodule k R) := Biproj

instance projectives_monoidal : (projectives k R).IsMonoidal where
  prop_unit := biproj _
  prop_tensor M N h g := by
    obtain ⟨_,_⟩ := h
    obtain ⟨_,_⟩ := g
    exact ⟨tensor_left M N,tensor_right M N⟩

end CatLib.FiniteEilenbergWatts
