/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:54:57 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.BalancedSquare

/-! # Naturality of comparisons between balanced tensor squares -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.TensorSquare
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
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
    {F F' : M ⟶ M'} {G G' : N ⟶ N'} {J J' K K' : P ⟶ P'} {H : P ⟶ Q} {L : P' ⟶ Q'}
    {a : F ⟶ F'} {b : G ⟶ G'} {s : J ⟶ J'} {t : K ⟶ K'}

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

/-- A 2-cell lies over a pair of transformations when its restriction to
exterior objects agrees with their product. -/
def Over (d : TensorSquare T S F G J) (d' : TensorSquare T S F' G' J')
    (a : F ⟶ F') (b : G ⟶ G') (s : J ⟶ J') : Prop :=
  ∀ m n, s.hom.hom.app (x m n) ≫ (d'.app m n).hom = (d.app m n).hom ≫
    S.tensor.obj.toFunctor.map (a.hom.hom.app m ×ₘ b.hom.hom.app n)

theorem tensorMap₂_over (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D E M'.carrier N'.carrier P'.carrier)
    (a : F ⟶ F') (b : G ⟶ G') :
    (tensorMapSquare T S F G).Over (tensorMapSquare T S F' G') a b (tensorMap₂ T S a b) :=
  tensorMap₂_app T S a b

variable {d : TensorSquare T S F G J} {d' : TensorSquare T S F' G' J'}
  {e : TensorSquare T S F G K} {e' : TensorSquare T S F' G' K'}

/-- The canonical comparison intertwines any two lifts of the same pair of 2-cells. -/
theorem Over.naturality (hs : d.Over d' a b s) (ht : e.Over e' a b t)
    (hd : d.Balanced) (he : e.Balanced) (hd' : d'.Balanced) (he' : e'.Balanced) :
    s ≫ (d'.comparison e' hd' he').hom = (d.comparison e hd he).hom ≫ t := by
  apply hom_ext
  apply T.toRelativeDeligneTensorProduct.ext_of_rightExact J.property K'.property
  intro m n
  apply (cancel_mono (e'.app m n).hom).mp
  change (s.hom.hom.app (x m n) ≫ (d'.comparison e' hd' he').hom.hom.hom.app (x m n)) ≫ _ =
    ((d.comparison e hd he).hom.hom.hom.app (x m n) ≫ t.hom.hom.app (x m n)) ≫ _
  rw [Category.assoc, comparison_hom_app, hs, Category.assoc, ht, comparison_hom_app_assoc]

theorem Over.changeTarget (hs : d.Over d' a b s)
    (i : S.tensor.obj.postcompose L.obj.toFunctor ≅ V.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (S.outer.postcompose L.obj) V.outer i) :
    (d.changeTarget i hi).Over (d'.changeTarget i hi) a b (s ▷ L) := by
  intro m n
  let R := L.obj.toFunctor
  let w := a.hom.hom.app m ×ₘ b.hom.hom.app n
  change R.map (s.hom.hom.app (x m n)) ≫ R.map (d'.app m n).hom ≫
      i.hom.hom.app (F'.obj.toFunctor.obj m,G'.obj.toFunctor.obj n) =
    (R.map (d.app m n).hom ≫ i.hom.hom.app _) ≫ V.tensor.obj.toFunctor.map w
  rw [← R.map_comp_assoc, hs, R.map_comp, Category.assoc, Category.assoc]
  exact congrArg (R.map (d.app m n).hom ≫ ·) (i.hom.hom.naturality w)

theorem Over.changeSource {R R' : Q ⟶ P'} {e : TensorSquare U S F G R}
    {e' : TensorSquare U S F' G' R'} {r : R ⟶ R'} (hr : e.Over e' a b r)
    (i : T.tensor.obj.postcompose H.obj.toFunctor ≅ U.tensor.obj)
    (hi : BalancedBifunctor.IsLinearIso (T.outer.postcompose H.obj) U.outer i) :
    (changeSource i hi e).Over (changeSource i hi e') a b (H ◁ r) := by
  intro m n
  change r.hom.hom.app (H.obj.toFunctor.obj (x m n)) ≫ R'.obj.toFunctor.map (i.hom.hom.app (m,n)) ≫
      (e'.app m n).hom =
    (R.obj.toFunctor.map (i.hom.hom.app (m,n)) ≫ (e.app m n).hom) ≫ _
  erw [← NatTrans.naturality_assoc, hr, Category.assoc]

end CatLib.FiniteSemisimpleBimoduleCategory.TensorSquare
