/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:13:32 +08:00
-/
module

public import CatLib.Models.RankFive.LPR12
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.FusionCategory.Fermionic.Zesting.Unitary
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-!
# A unitary realization of the dimension-twelve modification

Transport the order-two line to the Hilbert model of SU(2) at level
four. The dagger on homogeneous objects extends to the additive
completion and makes the modified category unitary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Fermionic
open Functor.Monoidal Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem Fermionic.Zest.IsBoson.map {X Y : Type*} [Category* X] [BraidedFusionCategory ℂ X]
    [Category* Y] [BraidedFusionCategory ℂ Y] {f : X} (b : Zest.IsBoson f)
    (F : X ⥤ Y) [F.Braided] [F.Full] [F.Faithful] : Zest.IsBoson (F.obj f) where
  square := ⟨μIso F f f ≪≫ F.mapIso b.square.some ≪≫ (εIso F).symm⟩
  ne_unit e := b.ne_unit ⟨F.preimageIso (e.some ≪≫ εIso F)⟩
  crossing := by
    apply (cancel_mono (μ F f f)).mp
    rw [← Functor.Braided.braided,b.crossing,F.map_id,Category.comp_id,Category.id_comp]

namespace RankFive.LPR12.Hilbert

def lift : LinearBraidedEquivalence ℂ (SlTwo.SU2 4) (SlTwo.SU2.Hilbert 4) :=
  (show LinearBraidedEquivalence ℂ (SlTwo.SU2.Hilbert 4) (SlTwo.SU2 4)
    from ⟨SlTwo.SU2.forgetBases 4⟩).symm

theorem nondegenerate : IsMugerNondegenerate (SlTwo.SU2.Hilbert 4) :=
  IsMugerNondegenerate.of_equivalence lift.equiv.functor (SlTwo.SU2.Boson.nondegenerate 1)

theorem boson : Zest.IsBoson (lift.equiv.functor.obj (SlTwo.SU2.Boson.J 1).rep) :=
  (SlTwo.SU2.Boson.isBoson (N:=1) (by decide)).map lift.equiv.functor

abbrev Space := Zest.Total boson nondegenerate

@[instance_reducible] def unitary : UnitaryFusionCategory Space :=
  Zest.unitaryFusion boson nondegenerate

def weights : SlTwo.Weight 4 ≃ SimpleClass Space :=
  ((SlTwo.SU2.labels 4).trans (SimpleClass.equivOfEquivalence lift.equiv)).trans
    (Zest.labels boson nondegenerate)

theorem weights_eq : categoryTable ℂ weights = SlTwo.modifiedTable 4 :=
  SlTwo.modified_of_table (N:=1) boson nondegenerate _
    ((categoryTable_of_equivalence (k:=ℂ) lift.equiv (SlTwo.SU2.labels 4)).trans
      (SlTwo.SU2.data 4).categoryTable_eq) (by decide)
    (SimpleClass.mapRepIso lift.equiv.functor (SlTwo.SU2.Boson.J 1)).symm

def labels : Fin 5 ≃ SimpleClass Space := registryLabels.trans weights

theorem categoryTable_eq : categoryTable ℂ labels = table .lpr12 := by
  change (categoryTable ℂ weights).restrict registryLabels.toEmbedding = _
  rw [weights_eq,registry]

def realization : FusionTable.UnitaryRealization.{1,0} (table_laws .lpr12) := by
  let := unitary
  exact .ofTable _ labels categoryTable_eq

end RankFive.LPR12.Hilbert
end CatLib
