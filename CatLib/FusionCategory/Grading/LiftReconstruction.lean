/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:27:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedReconstruction
public import CatLib.FusionCategory.Grading.LiftTransport

/-!
# Reconstructing equivalences over a fixed action

On a graded equivalence, the central marking recovers the crossed
lineators. Testing compatibility with the lift then requires only
one more square on each homogeneous object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
open CategoryTheory MonoidalCategory CategoricalGroupAction CrossedBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u

namespace CrossedBraiding
variable {k : Type u} {G C D B : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* B] [BraidedFusionCategory k B]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k C G} {τ : FusionGrading k D G}
    {S : CrossedBraiding γ} {T : CrossedBraiding τ}
    {J : B ⥤ C} [J.Monoidal] {K : B ⥤ D} [K.Monoidal]
    {L : Discrete G ⥤ BraidedAut k B} [L.Monoidal]
local notation "αg" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)

/-- Compatibility of a graded equivalence with the crossings for a lift. -/
def LiftCrossing.Matches (x : S.LiftCrossing J L) (y : T.LiftCrossing K L)
    (e : γ.GradedEquivalence τ) (i : J ⋙ e.equiv.functor ≅ K) : Prop :=
  ∀ {g : G} {m : C} (hm : γ.component k C g m) (X : B),
    mapPair e.equiv.functor (x.iso hm X).hom ≫ i.hom.app ((αg g).obj X) ▷ e.equiv.functor.obj m =
      e.equiv.functor.obj m ◁ i.hom.app X ≫ (y.iso (e.preserves _ _ hm) X).hom

variable (e : CrossedEquivalence S T)
local notation "F" => e.toFunctor

theorem CrossedEquivalence.mapPair_withMap {g : G} {m X Y : C} (hm : γ.component k C g m)
    (f : (act C g).obj X ⟶ Y) :
    mapPair (F) (S.withMap hm f) =
      T.withMap (e.component hm) ((lineatorIso F g).hom.app X ≫ (F).map f) := by
  rw [withMap,mapPair_post,mapPair,reassoc_of% e.cross hm X,μ_δ,Category.comp_id,withMap,
    comp_whiskerRight,Category.assoc]

theorem LiftComparison.preserves_iff_matches (hf : τ.IsFaithful) (x : LiftComparison J L)
    (y : LiftComparison K L) (i : J ⋙ (F) ≅ K) :
    x.Preserves y e.equiv.toModuleFunctor i ↔
      (x.toCrossing S).Matches (y.toCrossing T) e.toGraded i := by
  have w {g : G} {m : C} (hm : γ.component k C g m) (X : B) :
      mapPair (F) ((x.toCrossing S).iso hm X).hom ≫ i.hom.app ((αg g).obj X) ▷ (F).obj m =
        T.withMap (e.component hm)
          ((lineatorIso F g).hom.app (J.obj X) ≫ (F).map ((x.iso g).hom.app X) ≫
            i.hom.app ((αg g).obj X)) := by
    change mapPair (F) (S.withMap hm ((x.iso g).hom.app X)) ≫ _ = _
    rw [e.mapPair_withMap,T.withMap_comp,Category.assoc]
  constructor
  · intro h g m hm X
    exact (w hm X).trans ((congrArg (T.withMap (e.component hm)) (h g X)).trans
      (T.withMap_right _ _ _).symm)
  · intro h g X
    apply PreservesNeutral.withMap_ext_image (A := T) (e := e.toGraded) hf
    intro m hm
    exact (w hm X).symm.trans ((h hm X).trans (T.withMap_right _ _ _))

end CrossedBraiding

namespace LiftedExtension
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {B : Type*} [Category* B] [BraidedFusionCategory k B]
    {L : Discrete G ⥤ BraidedAut k B} [L.Monoidal]
    (X Y : LiftedExtension L)

abbrev crossing := X.lift.toCrossing X.extension.total.crossing

theorem isEquivalent_iff_graded :
    X.IsEquivalent Y ↔ ∃ e : X.extension.total.grading.GradedEquivalence Y.extension.total.grading,
      ∃ i : X.extension.inclusion ⋙ e.equiv.functor ≅ Y.extension.inclusion,
        i.hom.IsMonoidal ∧ PreservesHalfBraiding e.equiv.functor i X.extension.markedHalf
          Y.extension.markedHalf ∧ X.crossing.Matches Y.crossing e i := by
  constructor
  · rintro ⟨e,i,hi,h⟩
    exact ⟨e.toGraded,i,hi,(X.extension.preservesNeutral_iff Y.extension e.toGraded i).mp
      e.preservesNeutral,(LiftComparison.preserves_iff_matches e Y.extension.faithful _ _ i).mp h⟩
  · rintro ⟨e,i,hi,h,w⟩
    let r := ((X.extension.preservesNeutral_iff Y.extension e i).mpr h).upgrade
      X.extension.faithful Y.extension.faithful
    exact ⟨r,i,hi,(LiftComparison.preserves_iff_matches r Y.extension.faithful _ _ i).mpr w⟩

end LiftedExtension
end CatLib
