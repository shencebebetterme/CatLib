/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:44:56 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Dimension.GaloisRibbon

/-! # Galois conjugation of numbered realizations

The simple representatives, structural maps and ribbon twist are retained.
The conjugated scalar action gives a new based-ring identification by the
same fusion coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

/-- A tensor realization with the scalar action twisted by the inverse automorphism. -/
def Realization.conjugate (P : Realization k h) (σ : k ≃+* k) : Realization k h := by
  have ht := (conjugate_categoryTable σ P.labels).trans P.table_eq
  letI := FusionCategory.conjugate (C := P.C) σ
  exact ofTable k h P.C P.labels ht

/-- The same braiding on the conjugated tensor category. -/
def BraidedRealization.conjugate (P : BraidedRealization k h) (σ : k ≃+* k) :
    BraidedRealization k h :=
  .mk (P.toRealization.conjugate σ) (braiding := P.braiding)

/-- The same twist on the conjugated braided category. -/
def RibbonRealization.conjugate (P : RibbonRealization k h) (σ : k ≃+* k) :
    RibbonRealization k h :=
  .mk (P.toBraidedRealization.conjugate σ) P.ribbon

@[simp] theorem Realization.conjugate_labels (P : Realization k h) (σ : k ≃+* k) :
    (P.conjugate σ).labels = P.labels := rfl

open FusionCenter

/-- Reading numerical invariants at the original labels avoids unfolding
the realization and its transported scalar action. -/
theorem RibbonRealization.conjugate_twistScalar (P : RibbonRealization k h) (σ : k ≃+* k)
    (i : Fin n) :
    twistScalar k (P.conjugate σ).ribbon ((P.conjugate σ).labels i) =
      σ (twistScalar k P.ribbon (P.labels i)) :=
  CatLib.conjugate_twistScalar P.ribbon σ (P.labels i)

theorem RibbonRealization.conjugate_dimension (P : RibbonRealization k h) (σ : k ≃+* k)
    (i : Fin n) :
    ribbonSimpleDimensionOver k (P.conjugate σ).ribbon ((P.conjugate σ).labels i) =
      σ (ribbonSimpleDimensionOver k P.ribbon (P.labels i)) :=
  CatLib.conjugate_ribbonSimpleDimension P.ribbon σ (P.labels i)

theorem RibbonRealization.conjugate_sMatrix (P : RibbonRealization k h) (σ : k ≃+* k)
    (i j : Fin n) :
    (P.conjugate σ).ribbon.sMatrix k ((P.conjugate σ).labels i) ((P.conjugate σ).labels j) =
      σ (P.ribbon.sMatrix k (P.labels i) (P.labels j)) :=
  CatLib.conjugate_sMatrix P.ribbon σ (P.labels i) (P.labels j)

theorem RibbonRealization.conjugate_modular_iff (P : RibbonRealization k h) (σ : k ≃+* k) :
    (P.conjugate σ).ribbon.IsModular k ↔ P.ribbon.IsModular k :=
  CatLib.conjugate_isModular_iff P.ribbon σ

end CatLib.FusionTable
