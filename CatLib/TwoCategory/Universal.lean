/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:41 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import CatLib.TwoCategory.Yoneda

/-! # Biuniversal elements of a category-valued pseudofunctor

A cone category varying pseudofunctorially in its vertex has a bilimit
when a cone represents that pseudofunctor up to equivalence. Passing to
the opposite bicategory gives the corresponding bicolimit criterion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Opposite
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {F : Bᵒᵖ ⥤ᵖ Cat.{w,v}}
    {P Q X : B}
set_option backward.isDefEq.respectTransparency false

/-- The comparison `(X ⟶ P) ⥤ F(X)` sends `f` to `F(f)(c)`.
Being biuniversal asks for an equivalence of categories for every `X`. -/
def Biuniversal (F : Bᵒᵖ ⥤ᵖ Cat.{w,v}) {P : B} (c : F.obj (op P)) : Prop :=
  ∀ X : B, (Yoneda.action P F c (op X)).IsEquivalence

namespace Biuniversal
variable {c : F.obj (op P)} {d : F.obj (op Q)} (hc : Biuniversal F c)
include hc

/-- The mediating 1-cell for an object `z` of the fiber over `X`. -/
def lift (z : F.obj (op X)) : X ⟶ P :=
  letI := hc X
  (Yoneda.action P F c (op X)).objPreimage z

/-- The mediating comparison is an isomorphism in the given fiber. -/
def comparison (z : F.obj (op X)) :
    (F.map (hc.lift z).op).toFunctor.obj c ≅ z :=
  letI := hc X
  (Yoneda.action P F c (op X)).objObjPreimageIso z

/-- The full 2-cell universal property, including uniqueness. -/
theorem uniqueCell {f g : X ⟶ P}
    (u : (F.map f.op).toFunctor.obj c ⟶ (F.map g.op).toFunctor.obj c) :
    ∃! a : f ⟶ g, (F.map₂ (Bicategory.Opposite.op2 a)).toNatTrans.app c = u := by
  let := hc X
  let T := Yoneda.action P F c (op X)
  refine ⟨T.preimage (X := f) (Y := g) u, T.map_preimage (X := f) (Y := g) u, ?_⟩
  intro a h
  apply T.map_injective
  rw [Functor.map_preimage]
  exact h

variable (hd : Biuniversal F d)
include hd

/-- The composite of the two mediating arrows represents the original
universal element and is therefore isomorphic to the identity. -/
def roundTrip : hd.lift c ≫ hc.lift d ≅ 𝟙 P := by
  letI := hc P
  apply (Yoneda.action P F c (op P)).preimageIso
  exact (Cat.Hom.toNatIso (F.mapComp (hc.lift d).op (hd.lift c).op)).app c ≪≫
    (F.map (hd.lift c).op).toFunctor.mapIso (hc.comparison d) ≪≫
    hd.comparison c ≪≫ ((Cat.Hom.toNatIso (F.mapId (op P))).app c).symm

/-- Biuniversal elements have equivalent vertices, with the comparison
given by the mediating 1-cells. -/
def unique : Bicategory.Equivalence P Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (hc.roundTrip hd).symm (hd.roundTrip hc)

end Biuniversal
end CatLib.TwoCategory
