/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:59:17 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedFamily
public import CatLib.TwoCategory.Modules.Relative.Constraints
public import CatLib.TwoCategory.Modules.Relative.TransportTensor

/-! # The relative tensor product on marked families -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' M'' : MarkedFamily k I A B} {N N' N'' : MarkedFamily k I B C}
    {P P' : MarkedFamily k I C D} {Q : MarkedFamily k I D E}

local notation "T" M:max N:max => relativeTensor (M).base (N).base

/-- The distinguished object in the product is the pair of distinguished objects. -/
def tensor (M : MarkedFamily k I A B) (N : MarkedFamily k I B C) : MarkedFamily k I A C :=
  ⟨M.base.relativeProduct N.base, fun i => M.base.exterior N.base (M.pt i) (N.pt i)⟩

local infixl:71 " ⊠ " => tensor

/-- Tensor the underlying functors and use their specified point comparisons. -/
def Arrow.tensor (F : Arrow M M') (G : Arrow N N') : Arrow (M ⊠ N) (M' ⊠ N') :=
  ⟨tensorMap (T M N) (T M' N') F.map G.map, fun i => tensorPoint F.map G.map (F.pt i) (G.pt i)⟩

/-- The associator on marked families. -/
def Arrow.assoc (M : MarkedFamily k I A B) (N : MarkedFamily k I B C) (P : MarkedFamily k I C D) :
    Arrow (M ⊠ N ⊠ P) (M ⊠ (N ⊠ P)) :=
  ⟨(M.base.relativeAssociator N.base P.base).hom,
    fun i => M.base.relativeAssociator_pure N.base P.base (M.pt i) (N.pt i) (P.pt i)⟩

/-- Tensor compatible isomorphisms of functors. -/
def Cell.tensor {F F' : Arrow M M'} {G G' : Arrow N N'} (a : Cell F F') (b : Cell G G') :
    Cell (F.tensor G) (F'.tensor G') where
  iso := by
    let V := tensorHom (T M N) (T M' N')
    change V.obj (F.map,G.map) ≅ V.obj (F'.map,G'.map)
    exact V.mapIso (a.iso.prod b.iso)
  comm i := by
    let R := (T M' N').tensor.obj.toFunctor
    let e := tensorMapSquare (T M N) (T M' N') F.map G.map
    let e' := tensorMapSquare (T M N) (T M' N') F'.map G'.map
    change (tensorMap₂ (T M N) (T M' N') a.iso.hom b.iso.hom).hom.hom.app
        (M.base.exterior N.base (M.pt i) (N.pt i)) ≫
      (e'.app (M.pt i) (N.pt i)).hom ≫ R.map ((F'.pt i).hom ×ₘ (G'.pt i).hom) =
      (e.app (M.pt i) (N.pt i)).hom ≫ R.map ((F.pt i).hom ×ₘ (G.pt i).hom)
    erw [tensorMap₂_app_assoc, ← R.map_comp]
    exact congrArg (_ ≫ ·) (congrArg R.map (Prod.ext (a.comm i) (b.comm i)))

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
