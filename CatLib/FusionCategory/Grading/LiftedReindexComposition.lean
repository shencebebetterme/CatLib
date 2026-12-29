/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:51:31 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftDescentReindex

/-! # Composition of changes of labels for lifted extensions

The two restricted actions have the same underlying labels. Their
tensorators compare by the canonical monoidal isomorphism of the two
restriction functors. After this change of lift, the identity graded
equivalence respects both the central marking and the lifted crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftedExtension
open CategoryTheory MonoidalCategory CrossedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {G H : Type*} [Group G] [Group H]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L R : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [R.Monoidal]
    (X Y : LiftedExtension L) (η : L ≅ R) [η.hom.IsMonoidal]

/-- Keep the marked extension and postcompose its comparison of actions. -/
def change : LiftedExtension R where
  extension := X.extension
  lift := X.lift.change η inferInstance

@[simp] theorem change_iso (g : G) :
    (X.change η).lift.iso g = X.lift.iso g ≪≫ Functor.isoWhiskerRight
      ((BraidedAut.forget k C).mapIso (η.app (Discrete.mk g))) X.extension.inclusion := rfl

/-- The marking square is unchanged by a common isomorphism of the two actions. -/
theorem isEquivalent_change_iff :
    (X.change η).IsEquivalent (Y.change η) ↔ X.IsEquivalent Y := by
  have h (J : CrossedEquivalence X.extension.total.crossing Y.extension.total.crossing)
      (i : X.extension.inclusion ⋙ J.equiv.toFunctor ≅ Y.extension.inclusion) :
      (X.change η).lift.Preserves (Y.change η).lift J.equiv.toModuleFunctor i ↔
        X.lift.Preserves Y.lift J.equiv.toModuleFunctor i := by
    apply forall_congr'
    intro g
    apply forall_congr'
    intro Z
    let f := ((BraidedAut.forget k C).mapIso (η.app (Discrete.mk g))).app Z
    have p := i.hom.naturality f.hom
    simp only [change_iso,Iso.trans_hom,NatTrans.comp_app,
      Functor.isoWhiskerRight_hom,Functor.whiskerRight_app]
    erw [J.equiv.toFunctor.map_comp,Category.assoc,p]
    simp only [← Category.assoc]
    exact cancel_mono (Y.extension.inclusion.map f.hom)
  exact exists_congr fun J => exists_congr fun i => and_congr_right fun _ => h J i

variable {K : Type u} [Group K] (e : H ≃* G) (i : K ≃* H)
local notation "F" j:max => Discrete.monoidalFunctor (MulEquiv.toMonoidHom j)

variable (L) in
/-- The canonical comparison from successive restrictions to restriction
along the composite. All three group universes may differ. -/
def reindexIso : ((F i) ⋙ (F e) ⋙ L) ≅ ((F (i.trans e)) ⋙ L) :=
  (Functor.associator (F i) (F e) L).symm ≪≫
    Functor.isoWhiskerRight (Iso.refl ((F i) ⋙ (F e))) L

instance : (reindexIso L e i).hom.IsMonoidal := by
  let a : ((F i) ⋙ (F e)) ≅ (F (i.trans e)) := Iso.refl _
  let : a.hom.IsMonoidal := ⟨Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (F i) (F e) L).inv ≫ Functor.whiskerRight a.hom L))

omit [IsAlgClosed k] [L.Monoidal] in
@[simp] theorem reindexIso_app (g : K) :
    (reindexIso L e i).hom.app (Discrete.mk g) = 𝟙 _ := by
  change 𝟙 _ ≫ L.map (𝟙 _) = _
  rw [L.map_id,Category.id_comp]
  rfl

local notation "W" => change (reindex (reindex X e) i) (reindexIso L e i)
local notation "V" => reindex X (MulEquiv.trans i e)

theorem change_reindex_iso (g : K) :
    (W).lift.iso g = (V).lift.iso g := by
  rw [change_iso,reindex_iso,reindex_iso,reindex_iso]
  apply Iso.ext
  ext Z
  simp only [Iso.trans_hom,NatTrans.comp_app,
    Functor.isoWhiskerRight_hom,Functor.whiskerRight_app,Functor.mapIso_hom,
    Iso.app_hom,reindexIso_app]
  erw [(BraidedAut.forget k C).map_id,NatTrans.id_app,
    CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

attribute [local instance_reducible] change reindex BraidedCrossedExtension.reindex Gauging.Crossed.reindex

/-- Successive changes of labels agree with the composite, as extensions
with a fixed lift. The graded equivalence is the identity. -/
theorem isEquivalent_reindex_trans :
    (W).IsEquivalent (V) := by
  let a := (X.reindex e).extension.reindexInclusionIso i
  let b := X.extension.reindexInclusionIso e
  let c := X.extension.reindexInclusionIso (i.trans e)
  let : a.hom.IsMonoidal := inferInstanceAs
    ((X.reindex e).extension.reindexInclusionIso i).hom.IsMonoidal
  let : b.hom.IsMonoidal := inferInstanceAs (X.extension.reindexInclusionIso e).hom.IsMonoidal
  let : c.hom.IsMonoidal := inferInstanceAs
    (X.extension.reindexInclusionIso (i.trans e)).hom.IsMonoidal
  let d := Functor.rightUnitor (W).extension.inclusion
  let j := d ≪≫ a ≪≫ b ≪≫ c.symm
  have m : j.hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (d.hom ≫ a.hom ≫ b.hom ≫ c.inv))
  have h (Z : C) : j.hom.app Z = 𝟙 _ := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  apply (isEquivalent_iff_graded _ _).mpr
  refine ⟨FusionGrading.GradedEquivalence.refl (W).extension.total.grading,j,m,?_,?_⟩
  · intro T Z
    erw [h,((X.reindex e).extension.reindex_markedHalf i T Z),
      X.extension.reindex_markedHalf e T Z,X.extension.reindex_markedHalf (i.trans e) T Z]
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ▷ _ ≫ _
    simp only [whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.comp_id]
    rfl
  · intro g n hn T
    erw [h,h]
    unfold crossing CrossedBraiding.LiftComparison.toCrossing
    dsimp only
    rw [change_reindex_iso]
    unfold Functor.Monoidal.mapPair
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ 𝟙 _ ▷ _ = _ ◁ 𝟙 _ ≫ _
    simp only [whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.comp_id]
    rfl

@[simp] theorem reindex_trans_classOf [Finite K] :
    (W).classOf = (V).classOf :=
  classOf_eq_iff.mpr (isEquivalent_reindex_trans X e i)

end CatLib.LiftedExtension
