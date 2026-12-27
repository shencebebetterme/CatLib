/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:44:30 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Square
public import CatLib.TensorCategory.Module.BimoduleTensorSource

/-! # Relative tensor of bimodule functors and transformations

The tensor of a pair of bimodule functors descends along a chosen product.
The comparison on pure tensors is equivariant for both outer actions.
On 2-cells we descend the exterior product of the two transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]

variable {M M' : FiniteBimoduleCategory.{u,v} k C D}
    {N N' : FiniteBimoduleCategory.{u,v} k D E}
    {P P' : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (F : M ⟶ M') (G : N ⟶ N')

local notation "A₀" => T.toRelativeDeligneTensorProduct
local notation "A₁" => S.toRelativeDeligneTensorProduct
local notation "R" => forgetRight M M'
local notation "L" => forgetLeft N N'
local notation "J" => (A₀).mapModuleFunctors (A₁) ((R).obj F) ((L).obj G)
local notation "i" => (A₀).mapModuleFunctorsIso (A₁) ((R).obj F) ((L).obj G)

/-- Descend the two exterior lineators to a pair of bimodule functors. -/
def tensorLineators :
    T.LiftLineators (S.outer.mapExterior (A₁) F.obj G.obj F.property G.property) (J).obj (i) :=
  T.liftLineators _ _ _ (J).property P.leftBy P.rightBy P'.leftBy P'.rightBy

/-- Tensor product of 1-cells between chosen relative Deligne products. -/
def tensorMap : P ⟶ P' :=
  ⟨(tensorLineators T S F G).functor, (J).property⟩

/-- The product functor agrees with the exterior product, compatibly with
both outer module structures. -/
def tensorMapSquare : TensorSquare T S F G (tensorMap T S F G) where
  app m n := (A₀).mapModuleFunctorsApp (A₁) ((R).obj F) ((L).obj G) m n
  naturality a b := (i).hom.hom.naturality (a ×ₘ b)
  left X m n := by
    have h := (tensorLineators T S F G).left X m n
    rw [BalancedBifunctor.OuterActions.mapExterior_left] at h
    exact h
  right Y m n := by
    have h := (tensorLineators T S F G).right Y m n
    rw [BalancedBifunctor.OuterActions.mapExterior_right] at h
    exact h

variable {F G} {F' : M ⟶ M'} {G' : N ⟶ N'}
local notation "H" => (A₀).moduleFunctorProduct (A₁)

/-- Tensor product of bimodule transformations. -/
def tensorMap₂ (a : F ⟶ F') (b : G ⟶ G') : tensorMap T S F G ⟶ tensorMap T S F' G' :=
  (tensorMapSquare T S F G).hom (tensorMapSquare T S F' G') a b
    ((H).map ((R).map a ×ₘ (L).map b)).hom
    ((A₀).moduleFunctorProduct_map_app (A₁) ((R).map a) ((L).map b))

@[reassoc] theorem tensorMap₂_app (a : F ⟶ F') (b : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (tensorMap₂ T S a b).hom.hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫
      ((tensorMapSquare T S F' G').app m n).hom =
    ((tensorMapSquare T S F G).app m n).hom ≫
      S.tensor.obj.toFunctor.map (a.hom.hom.app m ×ₘ b.hom.hom.app n) :=
  (A₀).moduleFunctorProduct_map_app (A₁) ((R).map a) ((L).map b) m n

/-- Relative tensor is a functor on the product of the two hom categories. -/
def tensorHom : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P') where
  obj p := tensorMap T S p.1 p.2
  map a := tensorMap₂ T S a.1 a.2
  map_id p := by
    apply hom_ext
    exact congrArg (fun t => t.hom) ((H).map_id ((R).obj p.1, (L).obj p.2))
  map_comp a b := by
    apply hom_ext
    exact congrArg (fun t => t.hom) ((H).map_comp
      ((R).map a.1 ×ₘ (L).map a.2) ((R).map b.1 ×ₘ (L).map b.2))

end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

variable {M M' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (F : M ⟶ M') (G : N ⟶ N')

abbrev tensorLineators := FiniteBimoduleCategory.tensorLineators
  (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
  (P := P.toFinite) (P' := P'.toFinite) T S F G

abbrev tensorMap : P ⟶ P' :=
  FiniteBimoduleCategory.tensorMap
    (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) T S F G

abbrev tensorMapSquare : TensorSquare T S F G (tensorMap T S F G) :=
  FiniteBimoduleCategory.tensorMapSquare
    (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) T S F G

variable {F G} {F' : M ⟶ M'} {G' : N ⟶ N'}

abbrev tensorMap₂ (a : F ⟶ F') (b : G ⟶ G') : tensorMap T S F G ⟶ tensorMap T S F' G' :=
  FiniteBimoduleCategory.tensorMap₂
    (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) T S a b

@[reassoc] theorem tensorMap₂_app (a : F ⟶ F') (b : G ⟶ G') (m : M.carrier) (n : N.carrier) :
    (tensorMap₂ T S a b).hom.hom.app (T.tensor.obj.toFunctor.obj (m,n)) ≫
      ((tensorMapSquare T S F' G').app m n).hom =
    ((tensorMapSquare T S F G).app m n).hom ≫
      S.tensor.obj.toFunctor.map (a.hom.hom.app m ×ₘ b.hom.hom.app n) :=
  FiniteBimoduleCategory.tensorMap₂_app
    (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) T S a b m n

abbrev tensorHom : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P') :=
  FiniteBimoduleCategory.tensorHom
    (M := M.toFinite) (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) T S

end CatLib.FiniteSemisimpleBimoduleCategory
