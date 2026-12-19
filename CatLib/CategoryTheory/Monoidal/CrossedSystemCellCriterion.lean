/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:49:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemLineUnit

/-! # Two generator squares characterize transformations of crossed-product functors -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.Image
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees FactorImage
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {G C D : Type*} [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {P : CrossedSystem G C} {J : C ⥤ D} [J.Monoidal]
  {K : C ⥤ D} [K.Monoidal] {g h m : G}
  {A : P.Image J} {B : P.Image K}
open TensorCoefficient
set_option backward.isDefEq.respectTransparency false

theorem pass_iff {X Y U V L M S T : D} [(tensorRight L).Faithful]
    (s : S ⊗ X ≅ X ⊗ U) (t : T ⊗ Y ≅ Y ⊗ V) (x : X ⟶ Y) (u : U ⟶ V)
    (f : S ⟶ T) (l : L ⟶ M) [IsIso l] :
    (f ⊗ₘ (x ⊗ₘ l)) ≫ (FactorSquare.pass t M).hom =
      (FactorSquare.pass s L).hom ≫ (x ⊗ₘ (u ⊗ₘ l)) ↔
    (f ⊗ₘ x) ≫ t.hom = s.hom ≫ (x ⊗ₘ u) := by
  simp only [FactorSquare.pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc]
  rw [associator_inv_naturality_assoc,← associator_naturality,cancel_epi,
    ← assoc,← assoc,cancel_mono,← tensorHom_id,← tensorHom_id]
  simp only [tensorHom_comp_tensorHom,id_comp,comp_id]
  rw [tensorHom_def _ l,tensorHom_def _ l,cancel_mono]
  exact ⟨fun h => (tensorRight L).map_injective h,fun h => by rw [h]⟩

theorem split_monoidal (a : J ≅ K) [a.hom.IsMonoidal] (X Y : C) {L M : D}
    [(tensorRight L).Faithful] (l : L ≅ M) :
    (a.hom.app (X ⊗ Y) ⊗ₘ l.hom) ≫ (split K X Y M).hom =
      (split J X Y L).hom ≫ (a.hom.app X ⊗ₘ (a.hom.app Y ⊗ₘ l.hom)) := by
  apply (split_tensor l.hom).mpr
  apply (cancel_epi (Functor.LaxMonoidal.μ J X Y)).mp
  rw [← assoc,NatTrans.IsMonoidal.tensor,assoc,Functor.Monoidal.μ_δ,comp_id,
    Functor.Monoidal.μ_δ_assoc]

theorem line_iff (a : J ≅ K) [a.hom.IsMonoidal] (b : ∀ g, A.line g ≅ B.line g)
    (p : g*h = m) (Y : C)
    (hp : (a.hom.app (P.factor g h) ⊗ₘ (b m).hom) ≫ (B.prodAt p).hom =
      (A.prodAt p).hom ≫ ((b g).hom ⊗ₘ (b h).hom)) :
    (a.hom.app ((P.R g h).obj Y) ⊗ₘ (b m).hom) ≫ (B.lineEval p Y).hom =
      (A.lineEval p Y).hom ≫ ((b g).hom ⊗ₘ (a.hom.app Y ⊗ₘ (b h).hom)) ↔
    (a.hom.app ((P.twist g).obj Y) ⊗ₘ (b g).hom) ≫ (B.cross g Y).hom =
      (A.cross g Y).hom ≫ ((b g).hom ⊗ₘ a.hom.app Y) := by
  let := (A.inv m).isEquivalence_tensorRight
  let := (A.inv h).isEquivalence_tensorRight
  rw [line_split,line_split,← assoc]
  erw [split_monoidal a ((P.twist g).obj Y) (P.factor g h) (b m)]
  simp only [assoc,cancel_epi,← id_tensorHom,tensorHom_comp_tensorHom_assoc,comp_id,hp]
  rw [← pass_iff (A.cross g Y) (B.cross g Y) _ _ _ (b h).hom]
  have r := tensorHom_comp_tensorHom (𝟙 (J.obj ((P.twist g).obj Y))) (A.prodAt p).hom
    (a.hom.app ((P.twist g).obj Y)) ((b g).hom ⊗ₘ (b h).hom)
  rw [id_comp] at r
  rw [← r,assoc,cancel_epi]

namespace OnPairs
variable (a : OnPairs A B)

theorem cross (g : G) (Y : C) :
    ((a.base 1).hom.app ((P.twist g).obj Y) ⊗ₘ (a.line g).hom) ≫ (B.cross g Y).hom =
      (A.cross g Y).hom ≫ ((a.line g).hom ⊗ₘ (a.base 1).hom.app Y) := by
  apply (line_iff (a.base 1) a.line (rfl : g*1 = g*1) Y (a.product _)).mp
  rw [← a.formula,← a.formula,a.line_square]

end OnPairs

/-- The two squares of a 2-cell in generator coordinates. -/
@[ext] structure Change (A : P.Image J) (B : P.Image K) where
  base : J ≅ K
  [compatible : base.hom.IsMonoidal]
  line (g : G) : A.line g ≅ B.line g
  cross (g : G) (Y : C) :
    (base.hom.app ((P.twist g).obj Y) ⊗ₘ (line g).hom) ≫ (B.cross g Y).hom =
      (A.cross g Y).hom ≫ ((line g).hom ⊗ₘ base.hom.app Y)
  product (g h : G) :
    (base.hom.app (P.factor g h) ⊗ₘ (line (g*h)).hom) ≫ (B.product g h).hom =
      (A.product g h).hom ≫ ((line g).hom ⊗ₘ (line h).hom)

attribute [instance] Change.compatible

def OnPairs.change (a : OnPairs A B) : Change A B where
  base := a.base 1
  line := a.line
  cross := a.cross
  product g h := by simpa only [prod_self] using a.product (rfl : g*h = g*h)

namespace Change
variable (a : Change A B)

theorem prod (p : g*h = m) :
    (a.base.hom.app (P.factor g h) ⊗ₘ (a.line m).hom) ≫ (B.prodAt p).hom =
      (A.prodAt p).hom ≫ ((a.line g).hom ⊗ₘ (a.line h).hom) := by
  subst m
  rw [prod_self,prod_self]
  exact a.product g h

def pairs : OnPairs A B where
  obj g X := a.base.app X ⊗ᵢ a.line g
  natural g {X Y} f := by
    change J.map f ▷ _ ≫ (a.base.hom.app Y ⊗ₘ (a.line g).hom) =
      (a.base.hom.app X ⊗ₘ (a.line g).hom) ≫ K.map f ▷ _
    simp only [← tensorHom_id,tensorHom_comp_tensorHom,id_comp,comp_id,a.base.hom.naturality]
  tensor {g h m} p X Y := by
    let := (A.inv m).isEquivalence_tensorRight
    have t := (line_iff a.base a.line p Y (a.prod p)).mpr (a.cross g Y)
    change (a.base.hom.app (X ⊗ (P.R g h).obj Y) ⊗ₘ (a.line m).hom) ≫ _ =
      _ ≫ ((a.base.hom.app X ⊗ₘ (a.line g).hom) ⊗ₘ (a.base.hom.app Y ⊗ₘ (a.line h).hom))
    rw [eval_split,eval_split,← assoc,split_monoidal]
    simp only [assoc,← associator_inv_naturality,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      comp_id,id_comp,t]

theorem line_pairs (g : G) : a.pairs.line g = a.line g := by
  have h : a.base.hom.app (𝟙_ C) ≫ η K = η J := by
    apply (cancel_epi (Functor.LaxMonoidal.ε J)).mp
    rw [← assoc,NatTrans.IsMonoidal.unit,Functor.Monoidal.ε_η,Functor.Monoidal.ε_η]
  apply Iso.ext
  change (strip J _).inv ≫ (a.base.hom.app (𝟙_ C) ⊗ₘ (a.line g).hom) ≫ (strip K _).hom = _
  rw [strip_square h,Iso.inv_hom_id_assoc]

theorem change_pairs : a.pairs.change = a := by
  apply Change.ext
  · apply Iso.ext
    apply NatTrans.ext
    funext X
    let := (A.inv 1).isEquivalence_tensorRight
    have e := a.pairs.formula 1 X
    rw [line_pairs] at e
    change (a.base.hom.app X ⊗ₘ (a.line 1).hom) = _ at e
    rw [tensorHom_def _ (a.line 1).hom,tensorHom_def _ (a.line 1).hom,cancel_mono] at e
    exact (tensorRight (A.line 1)).map_injective e.symm
  · exact funext a.line_pairs

end Change

@[ext] theorem OnPairs.ext {a b : OnPairs A B} (h : ∀ g X, a.obj g X = b.obj g X) : a = b := by
  have e : a.obj = b.obj := funext fun g => funext (h g)
  cases a
  cases b
  cases e
  rfl

theorem OnPairs.pairs_change (a : OnPairs A B) : a.change.pairs = a := by
  apply OnPairs.ext
  intro g X
  exact Iso.ext (a.formula g X).symm

/-- Restriction and extension of monoidal transformations are mutually inverse. -/
def cellEquiv (A : P.Image J) (B : P.Image K) : Change A B ≃ OnPairs A B :=
  ⟨Change.pairs,OnPairs.change,Change.change_pairs,OnPairs.pairs_change⟩

end CatLib.CrossedSystem.Image
