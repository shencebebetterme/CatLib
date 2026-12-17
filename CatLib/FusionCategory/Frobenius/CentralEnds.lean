/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:58:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralJoin
public import CatLib.FusionCategory.Frobenius.CentralSplit

/-! # Lifting the fixed input and output of the diagonal contraction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
open Functor.LaxMonoidal Functor.Monoidal
variable [e.functor.Monoidal] [e.inverse.Monoidal] [e.counit.IsMonoidal]
    [T.tensor.obj.Monoidal] {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

open DiagonalObject SumFrame
variable {s : FusionTree I} (v : s.obj L ≅ 𝟙_ D) (ac : Associators L l w)
    (ub : Unitors s v l w) (t : ∀ i, Partner L i) (ct : DualBounds t v l w)
    (r : PivotalStructure C)
local notation "F" => e.inverse
local notation "ax" => dualImage (F) t A x
local notation "xx" => product (F) ax x
local notation "oo" => neutral (F) v
local notation "nn" => CentralLift.norm S P hp hw hz hd h

include ac ub ct hw in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem strand :
    Small (F) x (product (F) x xx) h (openStrand A) :=
  mapped_comp (F) _ _ _ h hw (mapped_left_inv (F) x v h ub)
    (mapped_comp (F) _ _ _ h hw (mapped_right (F) _ _ x h (mapped_cup (F) x v h t ct))
      (mapped_assoc (F) x ax x h ac))

variable (piv : SumFrame.Small e.inverse x (SumFrame.dualImage e.inverse t (Aᘁ : Center C)
    (SumFrame.dualImage e.inverse t A x)) h ((centerPivotal r).iso.app A).hom)
include ac ub ct hw piv in
omit [e.counit.IsMonoidal] [e.functor.Linear ℂ] [e.functor.Monoidal] in
theorem block :
    Small (F) xx (dualImage (F) t ((Aᘁ : Center C) ⊗ A) xx) h
      (dualBlockIso (centerPivotal r) A).inv :=
  mapped_comp (F) _ _ _ h hw (mapped_left (F) ax _ _ h piv)
    (mapped_dual_join (F) ax x v h hw ac ub t ct)

include ac ub ct piv in
theorem good_entrance :
    SourceMark.Good nn (mark S T e P x x)
      ((mark S T e P x oo).tensor ((pairMark S T e P xx t).tensor (mark S T e P oo x)))
      (entrance ℂ T r A.1) := by
  let a := dualImage (F) t ((Aᘁ : Center C) ⊗ A) xx
  have ha := strand e hw h x v ac ub t ct
  have hb := block e hw h x v ac ub t ct r piv
  have hs := good_split S T e P hp hw hz hd h x oo (product (F) a oo) (product (F) x xx)
  have ht := good_split S T e P hp hw hz hd h a xx oo x
  have f := mapped_comp (F) _ _ _ h hw ha
    (mapped_comp (F) _ _ _ h hw (mapped_left (F) x _ _ h hb)
      (mapped_left (F) x _ _ h (mapped_right_inv (F) a v h ub)))
  have g := mapped_comp (F) _ _ _ h hw ha (mapped_right_inv (F) (product (F) x xx) v h ub)
  have hm := good_pair S T e P hp hw hz hd h _ _ _ _ _ _ f g
  simp only [openStrand, Center.associator_hom_f, Center.leftUnitor_inv_f, Center.whiskerRight_f,
    Center.comp_f, Center.whiskerLeft_f, Center.rightUnitor_inv_f,
    dualBlockIso, Iso.trans_inv, centerTensorDual_inv, whiskerLeftIso_inv, Iso.symm_inv] at hm
  exact hm.thenGood (hs.thenGood (ht.left (mark S T e P x oo)))

include ub in
theorem good_exit (c : SourceMark.Coherent nn) :
    SourceMark.Good nn
      ((mark S T e P x oo).tensor ((SourceMark.one (forget S T e P)).tensor (mark S T e P oo x)))
      (mark S T e P x x) (exitWire ℂ T A.1) := by
  have f := mapped_right_unit (F) x v h ub
  have hm := good_pair S T e P hp hw hz hd h _ _ _ _ _ _ f f
  exact ((c.left_hom (mark S T e P oo x)).left (mark S T e P x oo)).thenGood
    ((good_tensor S T e P hp hw hz hd h x oo oo x).thenGood hm)

end CatLib.Frobenius.CentralLift
