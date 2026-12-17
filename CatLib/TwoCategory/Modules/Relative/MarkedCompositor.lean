/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:00:12 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedTensor
public import CatLib.TwoCategory.Modules.Relative.Compositor

/-! # Unit and compositor on marked families -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : MarkedFamily k I A B} {N N' N'' : MarkedFamily k I B C}
    {P P' : MarkedFamily k I C D} {Q : MarkedFamily k I D E}

local notation "T" M:max N:max => relativeTensor (M).base (N).base

local infixl:71 " ⊠ " => tensor
local notation "A₀" => (T M N).toRelativeDeligneTensorProduct
local notation "A₁" => (T M' N').toRelativeDeligneTensorProduct
local notation "A₂" => (T M'' N'').toRelativeDeligneTensorProduct

/-- The identity comparison is compatible with the chosen exterior points. -/
def Cell.tensorId (M : MarkedFamily k I A B) (N : MarkedFamily k I B C) :
    Cell ((Arrow.id M).tensor (Arrow.id N)) (Arrow.id (M ⊠ N)) where
  iso := FiniteSemisimpleBimoduleCategory.tensorId (T M N)
  comm i := by
    let R := (T M N).tensor.obj.toFunctor
    let e := tensorMapSquare (T M N) (T M N) (𝟙 M.base) (𝟙 N.base)
    change (T M N).toRelativeDeligneTensorProduct.mapIdentity.hom.app (R.obj (M.pt i,N.pt i)) ≫ 𝟙 _ =
      (e.app (M.pt i) (N.pt i)).hom ≫ R.map (𝟙 (M.pt i,N.pt i))
    erw [R.map_id, Category.comp_id, Category.comp_id]
    exact (T M N).toRelativeDeligneTensorProduct.mapIdentity_app (M.pt i) (N.pt i)

/-- The compositor is compatible with the prescribed images of both points. -/
def Cell.tensorComp (F : Arrow M M') (G : Arrow N N') (H : Arrow M' M'') (K : Arrow N' N'') :
    Cell ((F.tensor G).comp (H.tensor K)) ((F.comp H).tensor (G.comp K)) where
  iso := FiniteSemisimpleBimoduleCategory.tensorComp (T M N) (T M' N') (T M'' N'') F.map G.map H.map K.map
  comm i := by
    let V := (T M' N').tensor.obj.toFunctor
    let W := (T M'' N'').tensor.obj.toFunctor
    let j := (H.tensor K).map.obj.toFunctor
    let e := tensorMapSquare (T M N) (T M' N') F.map G.map
    let d := tensorMapSquare (T M' N') (T M'' N'') H.map K.map
    let s := tensorMapSquare (T M N) (T M'' N'') (F.map ≫ H.map) (G.map ≫ K.map)
    let c := FiniteSemisimpleBimoduleCategory.tensorComp (T M N) (T M' N') (T M'' N'') F.map G.map H.map K.map
    have t : c.hom.hom.hom.app (M.base.exterior N.base (M.pt i) (N.pt i)) ≫
        (s.app (M.pt i) (N.pt i)).hom =
      j.map (e.app (M.pt i) (N.pt i)).hom ≫
        (d.app (F.map.obj.toFunctor.obj (M.pt i)) (G.map.obj.toFunctor.obj (N.pt i))).hom :=
      (A₀).mapComposite_app (A₁) (A₂) ((forgetRight M.base M'.base).obj F.map)
        ((forgetLeft N.base N'.base).obj G.map) ((forgetRight M'.base M''.base).obj H.map)
        ((forgetLeft N'.base N''.base).obj K.map) (M.pt i) (N.pt i)
    change c.hom.hom.hom.app _ ≫ (s.app _ _).hom ≫
        W.map ((H.map.obj.toFunctor.map (F.pt i).hom ≫ (H.pt i).hom) ×ₘ
          (K.map.obj.toFunctor.map (G.pt i).hom ≫ (K.pt i).hom)) =
      j.map ((e.app _ _).hom ≫ V.map ((F.pt i).hom ×ₘ (G.pt i).hom)) ≫
        (d.app (M'.pt i) (N'.pt i)).hom ≫ W.map ((H.pt i).hom ×ₘ (K.pt i).hom)
    rw [reassoc_of% t, j.map_comp, Category.assoc]
    erw [reassoc_of% d.naturality (F.pt i).hom (G.pt i).hom, ← W.map_comp]
    rfl

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
