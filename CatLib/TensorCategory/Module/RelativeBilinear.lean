/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:19:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneMultilinear
public import CatLib.TensorCategory.Module.PairingDescent

/-! # Bilinear isomorphisms on a relative Deligne product

A natural isomorphism on exterior pairs of pairs extends uniquely
if it commutes with balancing in each variable separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory Functor DeligneTensorProduct
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u v
variable {k : Type*} [Field k] {D M N P : Type*} {A : Type u}
    [Category* D] [Category* M] [Category* N] [Category* P] [Category.{v} A]
    [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [Abelian M] [Abelian N] [Abelian P] [Abelian A]
    [Linear k M] [Linear k N] [Linear k P] [Linear k A]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
    {F G : P ⥤ P ⥤ A} (hf : DeligneTensorProduct.IsRightExactBilinear (k := k) F) (hg : DeligneTensorProduct.IsRightExactBilinear (k := k) G)
local notation "U" => T.tensor.obj.toFunctor
local notation "b" x:max d:max y:max => Iso.hom (T.tensor.obj.balance x d y)

include hf hg in
theorem existsUnique_iso₂
    (i : (U) ⋙ F ⋙ (whiskeringLeft _ _ _).obj (U) ≅ (U) ⋙ G ⋙ (whiskeringLeft _ _ _).obj (U))
    (l : ∀ m d n y, (F.map (b m d n)).app ((U).obj y) ≫ (i.hom.app (m,d ⊙ₗ n)).app y =
      (i.hom.app (m ⊙ᵣ d,n)).app y ≫ (G.map (b m d n)).app ((U).obj y))
    (r : ∀ x m d n, (F.obj ((U).obj x)).map (b m d n) ≫ (i.hom.app x).app (m,d ⊙ₗ n) =
      (i.hom.app x).app (m ⊙ᵣ d,n) ≫ (G.obj ((U).obj x)).map (b m d n)) :
    ∃! e : F ≅ G, ∀ x y,
      (e.hom.app ((U).obj x)).app ((U).obj y) = (i.hom.app x).app y := by
  choose a ha using fun x => T.exists_iso_of_rightExact (hf.1 ((U).obj x)) (hg.1 ((U).obj x))
    (BalancedBifunctor.isoMk (i.app x) (r x))
  have w (x y : M × N) :
      (a x).hom.app ((U).obj y) = (i.hom.app x).app y := ha x y.1 y.2
  have nat {x x' : M × N} (f : x ⟶ x') :
      F.map ((U).map f) ≫ (a x').hom = (a x).hom ≫ G.map ((U).map f) := by
    apply T.ext_on_pairs (hf.1 _) (hg.1 _)
    intro y
    rw [NatTrans.comp_app, NatTrans.comp_app, w, w]
    exact NatTrans.congr_app (i.hom.naturality f) y
  have bal (m d n) :
      F.map (b m d n) ≫ (a (m,d ⊙ₗ n)).hom = (a (m ⊙ᵣ d,n)).hom ≫ G.map (b m d n) := by
    apply T.ext_on_pairs (hf.1 _) (hg.1 _)
    intro y
    rw [NatTrans.comp_app, NatTrans.comp_app, w, w, l]
  let t (y : P) : T.tensor.obj.postcompose (F.flip.obj y) ≅ T.tensor.obj.postcompose (G.flip.obj y) :=
    BalancedBifunctor.isoMk (NatIso.ofComponents (fun x => (a x).app y)
      (fun f => NatTrans.congr_app (nat f) y)) (fun m d n => NatTrans.congr_app (bal m d n) y)
  choose c hc using fun y => T.exists_iso_of_rightExact (hf.2 y) (hg.2 y) (t y)
  have w' (x : M × N) (y : P) :
      (c y).hom.app ((U).obj x) = (a x).hom.app y := hc y x.1 x.2
  let e : F.flip ≅ G.flip := NatIso.ofComponents c (by
    intro y y' f
    apply T.ext_on_pairs (hf.2 _) (hg.2 _)
    intro x
    rw [NatTrans.comp_app, NatTrans.comp_app, w', w']
    exact (a x).hom.naturality f)
  refine ⟨(flipFunctor _ _ _).mapIso e, fun x y => (w' x _).trans (w x y), ?_⟩
  intro j hj
  apply Iso.ext
  exact hom₂_ext_of_detects hf hg T.ext_on_pairs fun x y =>
    (hj x y).trans ((w' x _).trans (w x y)).symm

end CatLib.RelativeDeligneTensorProduct
