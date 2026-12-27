/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:33:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PlacementComparison
public import CatLib.FusionCategory.Grading.LiftDescent
public import CatLib.FusionCategory.Grading.PicardLiftCrossing

/-! # Comparing the lift crossings in the two central markings -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
open CategoryTheory MonoidalCategory BimoduleFunctor CrossedBraiding
open Functor.Monoidal CategoricalGroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600
universe u

section
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D]
    {F J : B ⥤ C} {K : B ⥤ D} {I : C ⥤ D} [I.Monoidal]
    {i : J ⋙ I ≅ K} {X Y : B} {m : C} {e : F ≅ J}
    {s : m ⊗ F.obj X ≅ F.obj Y ⊗ m} {q : m ⊗ J.obj X ≅ J.obj Y ⊗ m}
    {t : I.obj m ⊗ K.obj X ≅ K.obj Y ⊗ I.obj m}

theorem PreservesPassage.of_changeSource
    (h : PreservesPassage I (Functor.isoWhiskerRight e I ≪≫ i) s t)
    (w : s.hom ≫ e.hom.app Y ▷ m = m ◁ e.hom.app X ≫ q.hom) :
    PreservesPassage I i q t := by
  apply (cancel_epi (I.obj m ◁ I.map (e.hom.app X))).mp
  change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
  rw [← mapPair_pre_assoc,← w,mapPair_post,Category.assoc,← comp_whiskerRight,
    ← Category.assoc,← whiskerLeft_comp]
  exact h
end

section
variable {k G B C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* B] [BraidedFusionCategory k B] [Category* C] [MonoidalCategory C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} {S : CrossedBraiding γ}
    {L : Discrete G ⥤ BraidedAut k B} [L.Monoidal]
    {F : B ⥤ C} [F.Monoidal] {I : C ⥤ D} [I.Monoidal] [I.Full]
    {J : B ⥤ D} [J.Monoidal] {d : C → G} {c : γ.SectorCover d I}
    (q : c.Crossing S F L) (hf : γ.IsFaithful) (i : (F ⋙ I) ≅ J) [i.hom.IsMonoidal]
local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)

theorem FusionGrading.SectorCover.Crossing.preservesPassage {g : G} {m : C} (h : d m = g)
    (X : B) :
    let x := (q.liftCrossing.toComparison hf).changeMarking i
    PreservesPassage I i (q.iso m h X) ((x.toCrossing S).iso (c.component h) X) := by
  let z := q.liftCrossing.toComparison hf
  have t : mapPair I (q.iso m h X).hom = S.withMap (c.component h) ((z.iso g).hom.app X) := by
    have e := q.test (c.component h) h (𝟙 _) X
    rw [ChargeSquare,id_whiskerRight,Category.id_comp,whiskerLeft_id,Category.comp_id] at e
    exact e.symm.trans (q.liftCrossing.comparisonIso_app hf g X (c.component h)).symm
  change mapPair I (q.iso m h X).hom ≫ _ = I.obj m ◁ i.hom.app X ≫
    S.withMap (c.component h) (((z.changeMarking i).iso g).hom.app X)
  rw [t,S.withMap_comp,S.withMap_right,z.changeMarking_app i g X]
end

namespace PicardMultiplication.CoherentReassociation
open CompatibleReassociation
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation) {b : P.NeutralCharge}
    {D : Discrete G ⥤ BraidedAut k B} [D.Monoidal] (t : b.Twist D)
local notation "A" g:max => Functor.obj (BraidedAut.action D) (Discrete.mk g)
local notation "Q" => a.identityCorrection

def pass (m : a.pieces) (X : B) :
    m ⊗ a.marking.obj X ≅ a.marking.obj ((A m.degree).obj X) ⊗ m :=
  ((a.half b X).β m).symm ≪≫ (a.left X m).symm ≪≫ inside t a.property.1 Q m X ≪≫
    a.left ((A m.degree).obj X) m

@[reassoc] theorem left_pass (m : a.pieces) (X : B) :
    (a.left X m).hom ≫ ((a.half b X).β m).hom ≫ (a.pass t m X).hom =
      (inside t a.property.1 Q m X).hom ≫ (a.left ((A m.degree).obj X) m).hom := by
  simp only [pass,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]

theorem placement_pass (m : a.pieces) (X : B) :
    (crossing t a.property.1 Q m X).hom ≫ (a.placement b ((A m.degree).obj X)).hom ▷ m =
      m ◁ (a.placement b X).hom ≫ (a.pass t m X).hom := by
  let E := a.placing b
  apply (cancel_epi (placeRight E X m).hom).mp
  have w := passage_spec E (X := X) (Y := (A m.degree).obj X) (m := m)
    (inside t a.property.1 Q m X)
  rw [← placeLeft_beta E X m,Category.assoc,Category.assoc,reassoc_of% a.placement_crossing b X m,
    a.placement_left_assoc,a.left_pass,placeLeft_beta_assoc]
  erw [reassoc_of% w,a.placement_left]
  rfl

def passages : (system a.property.1 Q).Passages a.marking D := by
  intro g m h X
  change m.degree = g at h
  subst g
  exact a.pass t m X

end PicardMultiplication.CoherentReassociation
end CatLib
