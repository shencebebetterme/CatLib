/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:06:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StageLift
public import CatLib.Models.FiniteGroupRepresentations.CosetStage

/-! # Free induction and a tower of coset algebras

The partial condensation takes the free module on a representation to
the free module on its restriction. This identification is uniquely
determined by the comparison of the two descent functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {H K : Subgroup G} (h : H ≤ K)

attribute [local instance] precomposeBraided subgroup_nonzero
local notation "T" => braidedRestriction k (MulEquiv.symm (Subgroup.subgroupOfEquivOfLe h))
local notation "J" => Subgroup.subgroupOf H K
local notation "N" => cosetRelativeCondensation k h
local notation "E" => cosetCondensation k (J)

/-- The direct coset condensation is monoidally isomorphic to the
linear braided equivalence obtained in two stages. -/
def cosetCondensationIso :
    (cosetCondensation k H).equiv.functor ≅
      (cosetCondensationInStages k h).equiv.functor :=
  (cosetStageComparison k h).1 ≪≫
    (Functor.associator (N).equiv.functor (E).equiv.functor (T).equiv.functor).symm

instance cosetCondensationIso_monoidal :
    (cosetCondensationIso k h).hom.IsMonoidal := by
  let : (cosetStageComparison k h).1.hom.IsMonoidal := (cosetStageComparison k h).2
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((cosetStageComparison k h).1.hom ≫
      (Functor.associator (N).equiv.functor (E).equiv.functor (T).equiv.functor).inv))

/-- The second free comparison, expressed using the original subgroup. -/
def freeOnCosetFiber :
    freeCoset k (J) ⋙ (E).equiv.functor ⋙ (T).equiv.functor ≅
      restrict k (J) ⋙ (T).equiv.functor :=
  (Functor.associator (freeCoset k (J)) (E).equiv.functor (T).equiv.functor).symm ≪≫
    Functor.isoWhiskerRight (freeCosetLocal k (J)) (T).equiv.functor

instance freeOnCosetFiber_monoidal :
    (freeOnCosetFiber k h).hom.IsMonoidal := by
  simp only [freeOnCosetFiber,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom]
  infer_instance

/-- Free induction commutes with the first condensation. The identification
is unique after requiring compatibility with the final restriction. -/
theorem freeCosetRelative :
    ∃! e : freeCoset k H ⋙ (N).equiv.functor ≅ restrict k K ⋙ freeCoset k (J),
      e.hom.IsMonoidal ∧
      Functor.whiskerRight e.hom ((E).equiv.functor ⋙ (T).equiv.functor) =
        (MonoidalQuotient.freeComparison (cosetStageComparison k h).1
          (freeCosetLocal k H) (restrictInStages k h) (freeOnCosetFiber k h)).hom := by
  let : (cosetStageComparison k h).1.hom.IsMonoidal := (cosetStageComparison k h).2
  exact MonoidalQuotient.existsUnique_freeComparison (cosetStageComparison k h).1
    (freeCosetLocal k H) (restrictInStages k h) (freeOnCosetFiber k h)

end CatLib.FiniteGroupRepresentations
