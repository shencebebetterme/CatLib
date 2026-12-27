/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:49:26 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Map
public import CatLib.TwoCategory.Modules.Relative.SquareComposition
public import CatLib.TensorCategory.Module.RelativeDeligneCompositor

/-! # Balanced squares of bimodule functors

A square respecting the middle balancing is determined by the induced
functors on the two factors. Any two such lifts admit a unique comparison
over the identity on the factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
universe u v
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M M' : FiniteBimoduleCategory.{u,v} k C D}
    {N N' : FiniteBimoduleCategory.{u,v} k D E}
    {P P' Q Q' : FiniteBimoduleCategory.{u,v} k C E}
    {T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier}
    {S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier}
    {U : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier Q.carrier}
    {V : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier Q'.carrier}
    {F : M ⟶ M'} {G : N ⟶ N'} {J : P ⟶ P'} {H : P ⟶ Q} {L : P' ⟶ Q'}

local notation "f" => F.obj.toFunctor
local notation "g" => G.obj.toFunctor
local notation "j" => J.obj.toFunctor
local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

namespace TensorSquare

/-- Compatibility with the middle action, expressed by the ordinary contraction. -/
def Balanced (d : TensorSquare T S F G J) : Prop :=
  ∀ (m : M.carrier) (z : D) (n : N.carrier),
    (j).map (T.tensor.obj.balance m z n).hom ≫ (d.app m (z ⊙ₗ n)).hom =
      (d.app (m ⊙ᵣ z) n).hom ≫ S.tensor.obj.contract z (δₗ f (mop z) m) (μₗ g z n)

/-- The comparison of exterior objects, now as a balanced isomorphism. -/
def exteriorIso (d : TensorSquare T S F G J) (h : d.Balanced) :
    T.tensor.obj.postcompose (j) ≅ S.tensor.obj.precompose F.obj.asRight.toFunctor (g) :=
  BalancedBifunctor.isoMk
    (NatIso.ofComponents (fun p => d.app p.1 p.2) (fun a => d.naturality a.1 a.2)) h

/-- The canonical tensor square is balanced. -/
theorem tensorMap_balanced (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (F : M ⟶ M') (G : N ⟶ N') : (tensorMapSquare T S F G).Balanced := by
  intro m z n
  have a := (T.toRelativeDeligneTensorProduct.mapModuleFunctorsIso S.toRelativeDeligneTensorProduct
    ((forgetRight M M').obj F) ((forgetLeft N N').obj G)).hom.comm m z n
  rw [RelativeDeligneTensorProduct.mapExterior_balance] at a
  exact a

section Comparison
variable {J' : P ⟶ P'} (d : TensorSquare T S F G J) (e : TensorSquare T S F G J')
  (hd : d.Balanced) (he : e.Balanced)

local notation "K" => T.toRelativeDeligneTensorProduct
local notation "a" => (K).isoOfRestriction ⟨J.obj.toFunctor,J.property⟩
  ⟨J'.obj.toFunctor,J'.property⟩ (d.exteriorIso hd ≪≫ (e.exteriorIso he).symm)

theorem comparison_app (m : M.carrier) (n : N.carrier) :
    (a).hom.app (x m n) ≫ (e.app m n).hom = (d.app m n).hom := by
  rw [RelativeDeligneTensorProduct.isoOfRestriction_app]
  change ((d.app m n).hom ≫ (e.app m n).inv) ≫ (e.app m n).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Two balanced lifts of the same pair are canonically isomorphic. -/
def comparison : J ≅ J' :=
  d.iso e (a) (d.comparison_app e hd he)

@[reassoc] theorem comparison_hom_app (m : M.carrier) (n : N.carrier) :
    (d.comparison e hd he).hom.hom.hom.app (x m n) ≫ (e.app m n).hom = (d.app m n).hom :=
  d.comparison_app e hd he m n

end Comparison

end TensorSquare
end CatLib.FiniteBimoduleCategory

namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
universe u v
variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P P' Q Q' : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    {T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier}
    {S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier}
    {U : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier Q.carrier}
    {V : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier Q'.carrier}
    {F : M ⟶ M'} {G : N ⟶ N'} {J : P ⟶ P'} {H : P ⟶ Q} {L : P' ⟶ Q'}

local notation "f" => F.obj.toFunctor
local notation "g" => G.obj.toFunctor
local notation "j" => J.obj.toFunctor
local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

namespace TensorSquare

section
variable {J' : P ⟶ P'} (d : TensorSquare T S F G J) (e : TensorSquare T S F G J')
  (hd : d.Balanced) (he : e.Balanced)

/-- Restriction of the general comparison to finite semisimple bimodule categories. -/
abbrev comparison : J ≅ J' :=
  FiniteBimoduleCategory.TensorSquare.comparison d e hd he

@[reassoc] theorem comparison_hom_app (m : M.carrier) (n : N.carrier) :
    (d.comparison e hd he).hom.hom.hom.app (x m n) ≫ (e.app m n).hom = (d.app m n).hom :=
  FiniteBimoduleCategory.TensorSquare.comparison_hom_app d e hd he m n
end

/-- The canonical tensor square is balanced. -/
theorem tensorMap_balanced (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (F : M ⟶ M') (G : N ⟶ N') : (tensorMapSquare T S F G).Balanced :=
  CatLib.FiniteBimoduleCategory.TensorSquare.tensorMap_balanced (M := M.toFinite)
    (M' := M'.toFinite) (N := N.toFinite) (N' := N'.toFinite) (P := P.toFinite)
    (P' := P'.toFinite) T S F G

/-- A linear isomorphism of pairings defines a square over identity functors. -/
def ofLinearIso (i : T.tensor.obj.postcompose H.obj.toFunctor ≅ U.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (T.outer.postcompose H.obj) U.outer i) :
    TensorSquare T U (𝟙 M) (𝟙 N) H where
  app m n := (BalancedBifunctor.forget.mapIso i).app (m,n)
  naturality p q := i.hom.hom.naturality (p ×ₘ q)
  left A m n := by
    change _ = _ ≫ _ ≫ U.tensor.obj.toFunctor.map (𝟙 _)
    rw [U.tensor.obj.toFunctor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans (hi.left A m n)
  right Y m n := by
    change _ = _ ≫ _ ≫ U.tensor.obj.toFunctor.map (𝟙 _)
    rw [U.tensor.obj.toFunctor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans (hi.right Y m n)

section Source
variable {K : Q ⟶ P'} (i : T.tensor.obj.postcompose H.obj.toFunctor ≅ U.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (T.outer.postcompose H.obj) U.outer i)
    (e : TensorSquare U S F G K)

/-- Paste a change of the source realization, retaining the same factor functors. -/
def changeSource : TensorSquare T S F G (H ≫ K) where
  app := ((ofLinearIso i hi).comp e).app
  naturality p q := ((ofLinearIso i hi).comp e).naturality p q
  left A m n := by
    have h := ((ofLinearIso i hi).comp e).left A m n
    change _ = _ ≫ _ ≫ S.tensor.obj.toFunctor.map ((μₗ f A m ≫ (f).map (𝟙 _)) ×ₘ 𝟙 _) at h
    rw [(f).map_id, Category.comp_id] at h
    exact h
  right Y m n := by
    have h := ((ofLinearIso i hi).comp e).right Y m n
    change _ = _ ≫ _ ≫ S.tensor.obj.toFunctor.map (𝟙 _ ×ₘ (μₗ g (mop Y) n ≫ (g).map (𝟙 _))) at h
    rw [(g).map_id, Category.comp_id] at h
    exact h

theorem changeSource_balanced (he : e.Balanced) : (changeSource i hi e).Balanced := by
  intro m z n
  let R := K.obj.toFunctor
  change R.map (H.obj.toFunctor.map _) ≫ R.map (i.hom.hom.app (m,z ⊙ₗ n)) ≫ _ =
    (R.map (i.hom.hom.app (m ⊙ᵣ z,n)) ≫ _) ≫ _
  have h := i.hom.comm m z n
  change H.obj.toFunctor.map _ ≫ _ = _ at h
  rw [← R.map_comp_assoc, h, R.map_comp, Category.assoc, Category.assoc]
  exact congrArg (R.map (i.hom.hom.app (m ⊙ᵣ z,n)) ≫ ·) (he m z n)

end Source

section Target
variable (d : TensorSquare T S F G J) (i : S.tensor.obj.postcompose L.obj.toFunctor ≅ V.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (S.outer.postcompose L.obj) V.outer i)

/-- Paste a change of the target realization, retaining the same factor functors. -/
def changeTarget : TensorSquare T V F G (J ≫ L) where
  app := (d.comp (ofLinearIso i hi)).app
  naturality p q := (d.comp (ofLinearIso i hi)).naturality p q
  left A m n := by
    have h := (d.comp (ofLinearIso i hi)).left A m n
    change _ = _ ≫ _ ≫ V.tensor.obj.toFunctor.map ((𝟙 _ ≫ μₗ f A m) ×ₘ 𝟙 _) at h
    rw [Category.id_comp] at h
    exact h
  right Y m n := by
    have h := (d.comp (ofLinearIso i hi)).right Y m n
    change _ = _ ≫ _ ≫ V.tensor.obj.toFunctor.map (𝟙 _ ×ₘ (𝟙 _ ≫ μₗ g (mop Y) n)) at h
    rw [Category.id_comp] at h
    exact h

theorem changeTarget_balanced (hd : d.Balanced) : (d.changeTarget i hi).Balanced := by
  intro m z n
  let R := L.obj.toFunctor
  have h := i.hom.contract_naturality z (δₗ f (mop z) m) (μₗ g z n)
  rw [BalancedBifunctor.postcompose_contract] at h
  change R.map ((j).map _) ≫ R.map (d.app m (z ⊙ₗ n)).hom ≫ _ =
    (R.map (d.app (m ⊙ᵣ z) n).hom ≫ _) ≫ _
  rw [← R.map_comp_assoc, hd, R.map_comp, Category.assoc, Category.assoc]
  exact congrArg (R.map (d.app (m ⊙ᵣ z) n).hom ≫ ·) h

end Target
end TensorSquare
end CatLib.FiniteSemisimpleBimoduleCategory
