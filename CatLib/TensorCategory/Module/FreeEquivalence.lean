/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:17:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeTransformation

/-! # The universal property of a free module category -/

@[expose] public section
noncomputable section
namespace CatLib.FreeModulePresentation
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
variable {I : M ⥤ N} (h : IsFree.{v,u} k C I)
    (l : ∀ X : C, rightExactLinear k N N (actionLeft N X))
    (l' : ∀ X : C, rightExactLinear k P P (actionLeft P X))


open Functor.LeftLinear

include l l' in
theorem IsFree.full : (h.restrict (P := P)).Full := by
  constructor
  intro F G f
  let η : I ⋙ F.obj.toFunctor ⟶ I ⋙ G.obj.toFunctor := f.hom
  let t := h.product.extendHom F.property G.property (spread (C := C) η)
  have w (X : C) (m : M) :
      μₗ F.obj.toFunctor X (I.obj m) ≫ t.app (X ⊙ₗ I.obj m) =
        X ⊴ₗ η.app m ≫ μₗ G.obj.toFunctor X (I.obj m) := by
    change _ ≫ t.app (h.product.tensor.obj.obj (X,m)) = _
    unfold t
    rw [DeligneTensorProduct.extendHom_app]
    exact μₗ_comp_δₗ_assoc F.obj.toFunctor X (I.obj m) _
  refine ⟨ObjectProperty.homMk ⟨t,h.equivariant l l' η t w F.property G.property⟩,?_⟩
  apply ObjectProperty.hom_ext
  ext m
  exact atSlice η t w m

theorem IsFree.faithful : (h.restrict (P := P)).Faithful := by
  constructor
  intro F G f g w
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply h.product.hom_ext F.property G.property
  rintro ⟨X,m⟩
  apply (cancel_epi (μₗ F.obj.toFunctor X (I.obj m))).mp
  have a : f.hom.hom.app (I.obj m) = g.hom.hom.app (I.obj m) :=
    congrArg (fun z => z.hom.app m) w
  exact (f.hom.comm X (I.obj m)).trans (by rw [a]; exact (g.hom.comm X (I.obj m)).symm)

include l l' in
/-- Universal property of the free module category, without exactness of M. -/
theorem IsFree.equivalence (r : ∀ n : P, rightExactLinear k C P (actionRight C n)) :
    (h.restrict (P := P)).IsEquivalence :=
  { faithful := h.faithful, full := h.full l l', essSurj := h.essSurj l l' r }

end CatLib.FreeModulePresentation
