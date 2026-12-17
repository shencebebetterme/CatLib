/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Identification
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo.Category
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankSix
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankSixX6

/-! # Exceptional multiplication rules for the module calculations -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 7 ≃ SimpleClass C}

namespace Exceptional

variable (eq : categoryTable ℂ e = based)
include eq

theorem mixed_rules (unit : e 0 = fusionUnitClass ℂ) (dims : Row.r2.Realizes e) :
    MixedTwo.Rules e := by
  refine ⟨unit,dims,?_,?_⟩
  · rw [eq]
    decide +kernel
  · rw [eq]
    decide +kernel

theorem based_dual (unit : e 0 = fusionUnitClass ℂ) (i : Fin 7) :
    fusionDualClass ℂ (e i) = e (dual i) := by
  let := SimpleClass.fintype ℂ C
  have q := (categoryTable_laws ℂ e).coeff_unit i (dual i)
  rw [eq, ← unit, e.symm_apply_apply] at q
  have cert : ∀ j, based j (dual j) 0 = 1 := by decide
  rw [cert] at q
  exact e.symm_apply_eq.mp (by split at q <;> first | assumption | contradiction)

theorem right_five (i j : Fin 7) :
    fusionMultiplicity ℂ (e i).rep (e 5).rep (e j).rep = RankSix.rightX5 i j := by
  change categoryTable ℂ e i 5 j = _
  rw [eq]
  revert i j
  decide +kernel

theorem right_six (i j : Fin 7) :
    fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = RankSixX6.rightX6 i j := by
  change categoryTable ℂ e i 6 j = _
  rw [eq]
  revert i j
  decide +kernel

end Exceptional

/-- In the exceptional case the rules used in the mixed rank-two and the two
rank-six calculations follow from the common center data. -/
theorem exceptional_rules (h : HeckeCenter C) (hm : h.m = candidate 2 1) :
    ∃ e : Fin 7 ≃ SimpleClass C, MixedTwo.Rules e ∧ categoryTable ℂ e = Exceptional.based ∧
      (∀ i, fusionDualClass ℂ (e i) = e (Exceptional.dual i)) ∧
      (∀ i j, fusionMultiplicity ℂ (e i).rep (e 5).rep (e j).rep = RankSix.rightX5 i j) ∧
      (∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = RankSixX6.rightX6 i j) ∧
      Nonempty (h.X 9 ≅ (e 6).rep) := by
  obtain ⟨e,unit,dims,eq,largest⟩ := h.exceptional_based hm
  exact ⟨e,Exceptional.mixed_rules eq unit dims,eq,Exceptional.based_dual eq unit,
    Exceptional.right_five eq,Exceptional.right_six eq,largest⟩

end CatLib.MoritaClassification.HeckeCenter
