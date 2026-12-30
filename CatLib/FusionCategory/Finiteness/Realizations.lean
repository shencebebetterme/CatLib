/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:46:39 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BasedClasses
public import CatLib.FusionCategory.Finiteness.BraidedRank
public import CatLib.FusionCategory.Grothendieck.MarkedClasses
public import CatLib.FusionCategory.Grothendieck.CategorificationDimension

/-!
# Finite realization classes for a single fusion table

Ocneanu rigidity applies to the chosen basis and to the unmarked tensor
classes. The table fixes the global Frobenius–Perron dimension, so the
bounds for braided and ribbon realizations work over the same field and
with the same arbitrary object and morphism universes.
-/

@[expose] public section
namespace CatLib.FusionTable
open CategoryTheory
universe u v w
variable (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

/-- Every realization has the global dimension computed from the table. -/
theorem Realization.globalFPDim {k : Type w} [Field k] [IsAlgClosed k]
    {h : t.Laws unit dual} (P : Realization.{u,v} k h) :
    fusionGlobalFPDim (C := P.C) k = t.globalFPDim :=
  globalFPDim_of_categorification h P.identification

variable [CharZero k]

/-- Ocneanu finiteness when each tensor equivalence must preserve the labels. -/
theorem Realization.finite_marked : Finite (Quotient (markedSetoid.{u,v} k h)) :=
  (finite_quotient_iff_finite_representatives _).mpr
    (Categorification.finite_based_multifusion_family
      (C := fun P : Realization k h => P.C) Realization.identification)

/-- Ocneanu finiteness allowing any permutation of the simple labels. -/
theorem Realization.finite_tensor : Finite (Quotient (tensorSetoid.{u,v} k h)) :=
  Categorification.finite_multifusion_classes
    (C := fun P : Realization k h => P.C) Realization.identification

/-- Retaining the braiding, including a possibly nontrivial symmetric center. -/
theorem BraidedRealization.finite_braided :
    Finite (Quotient (braidedSetoid.{u,v} k h)) :=
  (finite_braided_quotient_iff_bounded_dimension k
    (fun P : BraidedRealization k h => P.C)).mpr
      ⟨t.globalFPDim,fun P => P.toRealization.globalFPDim.le⟩

/-- Retaining both braiding and twist. -/
theorem RibbonRealization.finite_ribbon :
    Finite (Quotient (ribbonSetoid.{u,v} k h)) :=
  (finite_ribbon_quotient_iff_bounded_dimension k
    (C := fun P : RibbonRealization k h => P.C) ribbon).mpr
      ⟨t.globalFPDim,fun P => P.toRealization.globalFPDim.le⟩

end CatLib.FusionTable
