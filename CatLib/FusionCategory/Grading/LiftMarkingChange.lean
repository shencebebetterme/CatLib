/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:14:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedLift

/-! # Changing the marking in a comparison of tensor actions -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding.LiftComparison
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {k G C D : Type*} [Field k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {F H : C ⥤ D} [F.Monoidal] [H.Monoidal] {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    (x : LiftComparison F L) (i : F ≅ H) [i.hom.IsMonoidal]
local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)
local notation "M" g:max h:max => actionMul L (Discrete.mk g) (Discrete.mk h)

/-- Conjugate all the action comparisons by the same marking isomorphism. -/
def changeMarking : LiftComparison H L where
  iso g := Functor.isoWhiskerRight i.symm (act D g) ≪≫ x.iso g ≪≫ Functor.isoWhiskerLeft (A g) i
  monoidal g := by
    let := x.monoidal g
    exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight i.inv (act D g) ≫
      (x.iso g).hom ≫ Functor.whiskerLeft (A g) i.hom))
  product g h X := by
    have n := (mulIso D g h).hom.naturality (i.inv.app X)
    simp only [Functor.comp_map] at n
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,
      NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.map_comp,
      Category.assoc]
    erw [← reassoc_of% n,reassoc_of% (x.product g h X),i.hom.naturality,
      ← (act D g).map_comp_assoc (i.hom.app _),i.hom_inv_id_app,(act D g).map_id,Category.id_comp]
    rfl

theorem changeMarking_app (g : G) (X : C) :
    (act D g).map (i.hom.app X) ≫ ((x.changeMarking i).iso g).hom.app X =
      (x.iso g).hom.app X ≫ i.hom.app ((A g).obj X) := by
  change _ ≫ (act D g).map (i.inv.app X) ≫ _ = _
  rw [← Functor.map_comp_assoc,i.hom_inv_id_app,(act D g).map_id,Category.id_comp]
  rfl

end CatLib.CrossedBraiding.LiftComparison
