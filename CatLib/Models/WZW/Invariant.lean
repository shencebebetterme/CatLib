/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:08:53 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes
public import CatLib.Modular.Invariant
import CatLib.Modular.PositiveTwist

/-! # Modular invariants in Dynkin coordinates

Reordering the simple classes of the weight-lattice quantum group by
integrable weights transports categorical invariants to invariants of the
Kac–Peterson transform and conformal twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- The Schur scalar of a model twist in its Dynkin labelling. -/
theorem Model.twistScalar_eq {t : DynkinType} {k : ℕ} (m : Model t k) (a : Weight t k) :
    twistScalar ℂ (RibbonCategory.ribbon (C := m.C)) (m.labels a) = a.twist :=
  FusionCenter.twistScalar_of_iso (RibbonCategory.ribbon (C := m.C)) (m.labels a)
    (m.repIso a) (m.twist a)

/-- Physical invariants indexed by the simple objects of the model. -/
abbrev Model.IsInvariant {t : DynkinType} {k : ℕ} (m : Model t k) [Fintype (SimpleClass m.C)]
    (Z : Matrix (SimpleClass m.C) (SimpleClass m.C) ℂ) :=
  (RibbonCategory.ribbon (C := m.C)).IsInvariant ℂ Z

variable (t : DynkinType) (k : ℕ)

/-- Physical invariants of WZW modular data in the weight basis. -/
abbrev DynkinType.IsInvariant (Z : Matrix (Weight t k) (Weight t k) ℂ) :=
  IsModularInvariant (Weight.vacuum t k) (t.normalizedS k) Weight.twist Z

/-- Any realization with this vacuum and Hopf matrix has the same
invariants. The twist comparison is already part of the model. -/
theorem Model.invariant_iff (m : Model t k) [Fintype (SimpleClass m.C)]
    (v : m.labels (Weight.vacuum t k) = fusionUnitClass ℂ)
    (s : t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k)
    (Z : Matrix (SimpleClass m.C) (SimpleClass m.C) ℂ) :
    (RibbonCategory.ribbon (C := m.C)).IsInvariant ℂ Z ↔
      t.IsInvariant k (Z.submatrix m.labels m.labels) := by
  rw [RibbonStructure.IsInvariant,← IsModularInvariant.reindex_iff m.labels _ v,
    funext m.twistScalar_eq]
  have h := IsModularInvariant.scale_iff (t := fun a : Weight t k => a.twist)
    (o := Weight.vacuum t k) (Z := Z.submatrix m.labels m.labels)
    (S := ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels)
    (t.normalizedS_vacuum_ne_zero k (Weight.vacuum t k)) (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← h,s]
  simp only [one_mul,DynkinType.IsInvariant]

variable [Fintype (SimpleClass (quantumModel t k).C)]

theorem quantumModel_invariant_iff
    (Z : Matrix (SimpleClass (quantumModel t k).C) (SimpleClass (quantumModel t k).C) ℂ) :
    (quantumModel t k).IsInvariant Z ↔
      t.IsInvariant k (Z.submatrix (quantumModel t k).labels (quantumModel t k).labels) :=
  (quantumModel t k).invariant_iff t k (quantumModel_labels_vacuum t k)
    (quantumModel_normalizedS t k) Z

theorem quantumModel_invariant_ncard :
    {Z | (quantumModel t k).IsInvariant Z}.ncard =
      {Z | t.IsInvariant k Z}.ncard :=
  IsModularInvariant.ncard_reindex (quantumModel t k).labels _ _ (quantumModel_invariant_iff t k)

end CatLib.WZW
