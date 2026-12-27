/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:47:52 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.SquareComposition
public import CatLib.TwoCategory.Modules.Relative.Map
public import CatLib.TensorCategory.Module.RelativeDeligneCompositor

/-! # The compositor and identity comparison of the bimodule tensor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M M' M'' : FiniteBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (J : P ⟶ P')
    (H : M' ⟶ M'') (K : N' ⟶ N'') (L : P' ⟶ P'')

local notation "A₀" => T.toRelativeDeligneTensorProduct
local notation "A₁" => S.toRelativeDeligneTensorProduct
local notation "A₂" => U.toRelativeDeligneTensorProduct
local notation "f₀" => (forgetRight M M').obj F
local notation "g₀" => (forgetLeft N N').obj G
local notation "h₀" => (forgetRight M' M'').obj H
local notation "k₀" => (forgetLeft N' N'').obj K

/-- The identity constraint of the relative tensor pseudofunctor. -/
def tensorId : tensorMap T T (𝟙 M) (𝟙 N) ≅ 𝟙 P :=
  (tensorMapSquare T T (𝟙 M) (𝟙 N)).iso (TensorSquare.identity T) (A₀).mapIdentity
    (fun m n => (Category.comp_id _).trans ((A₀).mapIdentity_app m n))

/-- The compositor, oriented from the composite of the two tensor products
to the tensor product of the composites. -/
def tensorComp : tensorMap T S F G ≫ tensorMap S U H K ≅ tensorMap T U (F ≫ H) (G ≫ K) :=
  ((tensorMapSquare T S F G).comp (tensorMapSquare S U H K)).iso
    (tensorMapSquare T U (F ≫ H) (G ≫ K))
    ((A₀).mapComposite (A₁) (A₂) f₀ g₀ h₀ k₀)
    ((A₀).mapComposite_app (A₁) (A₂) f₀ g₀ h₀ k₀)

end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' N'' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' P'' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (U : BimoduleTensorProduct.{v,u} k C D E M''.carrier N''.carrier P''.carrier)
    (F : M ⟶ M') (G : N ⟶ N') (J : P ⟶ P')
    (H : M' ⟶ M'') (K : N' ⟶ N'') (L : P' ⟶ P'')

abbrev tensorId : tensorMap T T (𝟙 M) (𝟙 N) ≅ 𝟙 P :=
  FiniteBimoduleCategory.tensorId (M := M.toFinite) (N := N.toFinite) (P := P.toFinite) T

abbrev tensorComp : tensorMap T S F G ≫ tensorMap S U H K ≅ tensorMap T U (F ≫ H) (G ≫ K) :=
  FiniteBimoduleCategory.tensorComp
    (M := M.toFinite) (M' := M'.toFinite) (M'' := M''.toFinite)
    (N := N.toFinite) (N' := N'.toFinite) (N'' := N''.toFinite)
    (P := P.toFinite) (P' := P'.toFinite) (P'' := P''.toFinite) T S U F G H K

end CatLib.FiniteSemisimpleBimoduleCategory
