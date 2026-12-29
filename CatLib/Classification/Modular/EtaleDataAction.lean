/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:22:52 +08:00
-/
module

public import CatLib.Classification.Modular.EtaleOrbits
public import CatLib.Classification.Modular.DataLift
public import CatLib.Modular.RibbonAction

/-! # Transport of étale algebras by marked modular data

Through rank five every unit-preserving identification of the two
matrices has a ribbon lift. At ranks two to five the resulting
order isomorphism of connected étale algebra classes is uniquely
determined by transport of the multiplicity vector. This gives
functoriality without choosing coherent lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv
open CategoryTheory CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D] [BraidedFusionCategory ℂ A]
    {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure A}
    (e : ModularDataEquiv ℂ r s) (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)

/-- The induced isomorphism of posets, computed using any lift. -/
def etaleEquiv : CondensableAlgebraClass ℂ C ≃o CondensableAlgebraClass ℂ D :=
  (e.lifts_of_rank_le_five m hi).choose.condensableClasses

theorem multiplicity_etaleEquiv (x : CondensableAlgebraClass ℂ C) (i : SimpleClass C) :
    (e.etaleEquiv m hi x).multiplicity (e.labels i) = x.multiplicity i := by
  rw [← (e.lifts_of_rank_le_five m hi).choose_spec.2]
  exact multiplicity_map _ _ _

theorem trivialTwist_etaleEquiv (x : CondensableAlgebraClass ℂ C) :
    (e.etaleEquiv m hi x).TrivialTwist s ↔ x.TrivialTwist r :=
  trivialTwist_map _ (e.lifts_of_rank_le_five m hi).choose_spec.1 x

include lo in
theorem etaleEquiv_eq_iff (x : CondensableAlgebraClass ℂ C) (y : CondensableAlgebraClass ℂ D) :
    e.etaleEquiv m hi x = y ↔ ∀ i, y.multiplicity (e.labels i) = x.multiplicity i := by
  constructor
  · rintro rfl
    exact e.multiplicity_etaleEquiv m hi x
  · intro h
    have rank := Nat.card_congr e.labels
    apply (e.modular_iff.mp m).condensable_ext (lo.trans_eq rank) (rank.ge.trans hi)
    intro j
    obtain ⟨i, rfl⟩ := e.labels.surjective j
    exact (e.multiplicity_etaleEquiv m hi x i).trans (h i).symm

include lo in
/-- Any braided lift of the prescribed permutation induces exactly
this order isomorphism. -/
theorem etaleEquiv_of_labels (F : LinearBraidedEquivalence ℂ C D)
    (h : SimpleClass.equivOfEquivalence F.equiv = e.labels) :
    e.etaleEquiv m hi = F.condensableClasses := by
  apply OrderIso.ext
  funext x
  apply (e.etaleEquiv_eq_iff m lo hi _ _).mpr
  rw [← h]
  exact multiplicity_map F x

include lo in
theorem etaleEquiv_refl :
    (refl ℂ r).etaleEquiv m hi = OrderIso.refl _ := by
  apply OrderIso.ext
  funext x
  exact ((refl ℂ r).etaleEquiv_eq_iff m lo hi _ _).mpr fun _ => rfl

include lo in
theorem etaleEquiv_trans (f : ModularDataEquiv ℂ s t) :
    (e.trans f).etaleEquiv m hi = (e.etaleEquiv m hi).trans
      (f.etaleEquiv (e.modular_iff.mp m) ((Nat.card_congr e.labels).ge.trans hi)) := by
  apply OrderIso.ext
  funext x
  apply ((e.trans f).etaleEquiv_eq_iff m lo hi _ _).mpr
  intro i
  exact (f.multiplicity_etaleEquiv (e.modular_iff.mp m) ((Nat.card_congr e.labels).ge.trans hi)
    (e.etaleEquiv m hi x) (e.labels i)).trans (e.multiplicity_etaleEquiv m hi x i)

include lo in
theorem etaleEquiv_symm :
    e.symm.etaleEquiv (e.modular_iff.mp m) ((Nat.card_congr e.labels).ge.trans hi) =
      (e.etaleEquiv m hi).symm := by
  apply OrderIso.ext
  funext y
  apply ((e.etaleEquiv m hi).eq_symm_apply).mpr
  exact (e.etaleEquiv_eq_iff m lo hi _ _).mpr fun i => by
    have h := e.symm.multiplicity_etaleEquiv (e.modular_iff.mp m)
      ((Nat.card_congr e.labels).ge.trans hi) y (e.labels i)
    simpa only [symm, Equiv.symm_apply_apply] using h.symm

end CatLib.ModularDataEquiv
