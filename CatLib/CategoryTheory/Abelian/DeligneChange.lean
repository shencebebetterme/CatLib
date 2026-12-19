/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:13:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Abelian.DeligneMultilinear

/-! # Changing the exterior product and extending isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits Functor
universe v u
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    (T : DeligneTensorProduct.{v,u} k C M N)
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]

/-- An isomorphic bifunctor presents the same Deligne product. -/
def change {H : C × M ⥤ N} (e : T.tensor.obj ≅ H) : DeligneTensorProduct.{v,u} k C M N where
  tensor := ⟨H,fun m => rightExactLinear_of_iso (T.tensor.property.1 m)
    (isoWhiskerLeft (Prod.sectL C m) e), fun X => rightExactLinear_of_iso (T.tensor.property.2 X)
    (isoWhiskerLeft (Prod.sectR X M) e)⟩
  universal A _ _ _ := by
    have := T.universal A
    apply Functor.isEquivalence_of_iso (F := deligneRestriction k A T.tensor)
    refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (isoWhiskerRight e F.obj)) ?_
    intro F G f
    apply ObjectProperty.hom_ext
    ext p
    exact (f.hom.naturality (e.hom.app p)).symm

local notation "J" => T.tensor.obj
local notation "rexN" => rightExactLinear k N P

/-- Extension with a computation rule on exterior products. -/
def extendIsoTo {F G : N ⥤ P} (f : rexN F) (g : rexN G) (e : (J) ⋙ F ≅ (J) ⋙ G) : F ≅ G where
  hom := T.extendHom f g e.hom
  inv := T.extendHom g f e.inv
  hom_inv_id := T.hom_ext f f fun a => by
    rw [NatTrans.comp_app,extendHom_app,extendHom_app,e.hom_inv_id_app]; rfl
  inv_hom_id := T.hom_ext g g fun a => by
    rw [NatTrans.comp_app,extendHom_app,extendHom_app,e.inv_hom_id_app]; rfl

@[simp] theorem extendIsoTo_app {F G : N ⥤ P} (f : rexN F) (g : rexN G)
    (e : (J) ⋙ F ≅ (J) ⋙ G) (p : C × M) :
    (T.extendIsoTo f g e).hom.app ((J).obj p) = e.hom.app p :=
  T.extendHom_app f g e.hom p

end CatLib.DeligneTensorProduct
