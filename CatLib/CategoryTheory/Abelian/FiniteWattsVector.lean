/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:24:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsProjective
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.HopfAlgebra.ModuleFiberExact

/-! # The balanced universal property after restriction to the base field -/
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

open FiniteRightAdjoint

theorem vector_desc {X : ModuleCat.{u} k} [FiniteDimensional k X]
    (g : N.V →+ ((U).obj M.V ⟶ X))
    (h : ∀ a : R, ∀ y, g (a • y) = (U).map (M.action (op a)).asHom ≫ g y) :
    ∃ f : (U).obj (M ⊗ N).V ⟶ X, ∀ y, (U).map (relativePair M N y) ≫ f = g y := by
  let := finiteAbelian_fgModuleCat k R
  obtain ⟨Q,_,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := FGModuleCat.{u} R) k
  let : FiniteDimensional k ((U).obj Q ⟶ X) :=
    FiniteDimensional.of_injective ModuleCat.homLinearEquiv.toLinearMap
      ModuleCat.homLinearEquiv.injective
  obtain ⟨P,⟨p⟩⟩ := representable_of_separator k (U) Q sep X
  let t : (U).obj P ⟶ X := p.homEquiv (𝟙 P)
  have z : ⇑(evaluate k (U) t M.V) = ⇑(p.homEquiv (X := M.V)) := by
    funext f
    exact (p.homEquiv_comp f (𝟙 P)).symm.trans (congrArg p.homEquiv (comp_id _))
  let e : (M.V ⟶ P) ≃ₗ[k] ((U).obj M.V ⟶ X) :=
    LinearEquiv.ofBijective (evaluate k (U) t M.V)
      (by rw [z]; exact Equiv.bijective _)
  let b := e.symm.toLinearMap.toAddMonoidHom.comp g
  have eq (y : N.V) : (U).map (b y) ≫ t = g y := e.apply_symm_apply _
  have hb (a : R) (y : N.V) : b (a • y) = (M.action (op a)).asHom ≫ b y := by
    apply e.injective
    change (U).map _ ≫ t = (U).map _ ≫ t
    rw [eq,h,Functor.map_comp,assoc,eq]
  obtain ⟨p,hp,_⟩ := relativePair_universal M N b hb
  exact ⟨(U).map p ≫ t,fun y => by rw [← Functor.map_comp_assoc,hp,eq]⟩

theorem pair_ext_add {X : Type*} [AddCommMonoid X] (f g : (M ⊗ N).V →+ X)
    (h : ∀ x y, f (pair M N x y) = g (pair M N x y)) : f = g := by
  ext z
  obtain ⟨l,rfl⟩ := pair_sum M N z
  simp only [map_list_sum,List.map_map,Function.comp_def,h]

end CatLib.FiniteEilenbergWatts
