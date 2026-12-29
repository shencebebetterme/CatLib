/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:59 +08:00
-/
module

public import CatLib.Classification.Modular.DataLift
public import CatLib.FusionCategory.Dimension.GaloisRibbon

/-! # Detecting equivalence to a particular conjugate

The same field automorphism and the same bijection must transport
all entries. The exact bijection in the comparison lifts to an actual
braided equivalence preserving the given ribbon. The two categories
may live in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}
    (hm : r.IsModular ℂ) (rank : Nat.card (SimpleClass C) ≤ 5)
    (σ : ℂ ≃+* ℂ)

include hm rank

/-- The field automorphism and relabeling in the data comparison are
retained in the lifted equivalence. -/
theorem lift_conjugate (f : SimpleClass C ≃ SimpleClass D)
    (u : f (fusionUnitClass ℂ) = fusionUnitClass ℂ)
    (a : ∀ i j, r.sMatrix ℂ i j = σ (s.sMatrix ℂ (f i) (f j)))
    (t : ∀ i, twistScalar ℂ r i = σ (twistScalar ℂ s (f i))) :
    letI := FusionCategory.conjugate (C := D) σ
    ∃ E : LinearBraidedEquivalence ℂ C D,
      TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ∧
      SimpleClass.equivOfEquivalence E.equiv = f := by
  have b := conjugate_sMatrix s σ
  have w := conjugate_twistScalar s σ
  let := FusionCategory.conjugate (C := D) σ
  let := BraidedFusionCategory.ofExisting ℂ D
  let e : ModularDataEquiv ℂ r s := {
    labels := f
    unit := u
    entry i j := (a i j).trans (b _ _).symm
    twist i := (t i).trans (w _).symm }
  exact e.lifts_of_rank_le_five hm rank

theorem equivalentAfterConjugation_iff :
    EquivalentAfterConjugation (k := ℂ) r s σ ↔
      ∃ f : SimpleClass C ≃ SimpleClass D, f (fusionUnitClass ℂ) = fusionUnitClass ℂ ∧
        (∀ i j, r.sMatrix ℂ i j = σ (s.sMatrix ℂ (f i) (f j))) ∧
        ∀ i, twistScalar ℂ r i = σ (twistScalar ℂ s (f i)) := by
  have b := conjugate_sMatrix s σ
  have w := conjugate_twistScalar s σ
  have L := lift_conjugate (s := s) hm rank σ
  let := FusionCategory.conjugate (C := D) σ
  let := BraidedFusionCategory.ofExisting ℂ D
  constructor
  · intro h
    obtain ⟨e⟩ := (equivalent_iff_modularDataEquiv hm rank).mp h
    exact ⟨e.labels,e.unit,fun i j => (e.entry i j).trans (b _ _),
      fun i => (e.twist i).trans (w _)⟩
  · rintro ⟨f,u,a,t⟩
    obtain ⟨E,h,_⟩ := L f u a t
    exact (equivalentOver_iff_isRibbonEquivalent ℂ r s).mp ⟨E,h⟩

end CatLib.RibbonStructure
