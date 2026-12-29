/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:04:42 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Cancellation

/-! # The anisotropic representative minimizes global Perron dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Model k}

theorem Step.four_mul_globalFPDim_le (s : Step X Y) :
    4 * fusionGlobalFPDim (C:=Y.C) k ≤ fusionGlobalFPDim (C:=X.C) k := by
  cases s with
  | condense A h proper => exact LocalModules.four_mul_globalFPDim_le k A h X.nd proper

/-- There is no room for a nontrivial connected étale algebra below dimension four. -/
theorem anisotropic_of_lt_four (d : fusionGlobalFPDim (C:=X.C) k < 4) :
    IsCompletelyAnisotropic k X.C := by
  rw [anisotropic_iff_terminal]
  intro Y s
  linarith [s.four_mul_globalFPDim_le,one_le_fusionGlobalFPDim k Y.C]

/-- At the boundary, a proper condensation would force the Witt class to vanish. -/
theorem anisotropic_of_le_four_of_ne_zero
    (d : fusionGlobalFPDim (C:=X.C) k ≤ 4) (z : classOf X ≠ 0) :
    IsCompletelyAnisotropic k X.C := by
  rw [anisotropic_iff_terminal]
  intro Y s
  have y : fusionGlobalFPDim (C:=Y.C) k = 1 := by
    linarith [s.four_mul_globalFPDim_le,one_le_fusionGlobalFPDim k Y.C]
  exact z (s.class_eq.trans (zero_of_units Y
    ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp y)))

theorem Step.globalFPDim_lt (s : Step X Y) :
    fusionGlobalFPDim (C:=Y.C) k < fusionGlobalFPDim (C:=X.C) k :=
  lt_of_not_ge fun h => s.height_lt.not_ge (Nat.floor_mono h)

theorem Reduces.globalFPDim_le (r : Reduces X Y) :
    fusionGlobalFPDim (C:=Y.C) k ≤ fusionGlobalFPDim (C:=X.C) k := by
  induction r with
  | refl => exact le_rfl
  | tail _ t ih => exact t.globalFPDim_lt.le.trans ih

/-- Minimality among all representatives detects complete anisotropy. -/
theorem anisotropic_iff_minimal_dimension (X : Model k) :
    IsCompletelyAnisotropic k X.C ↔
      ∀ Y : Model k, classOf X = classOf Y →
        fusionGlobalFPDim (C:=X.C) k ≤ fusionGlobalFPDim (C:=Y.C) k := by
  constructor
  · intro a Y e
    obtain ⟨T,r,b,q⟩ := exists_anisotropic_reduction Y
    obtain ⟨E⟩ := anisotropic_unique (e.trans q) a b
    exact (fusionGlobalFPDim_equivalence k E.equiv).le.trans r.globalFPDim_le
  intro h
  rw [anisotropic_iff_terminal]
  exact fun Y s => s.globalFPDim_lt.not_ge (h Y s.class_eq)

/-- An anisotropic representative is Witt trivial precisely in dimension one. -/
theorem class_eq_zero_of_anisotropic_iff (a : IsCompletelyAnisotropic k X.C) :
    classOf X = 0 ↔ fusionGlobalFPDim (C:=X.C) k = 1 := by
  constructor
  · intro h
    obtain ⟨L,e,d⟩ := (class_eq_zero_iff_hasLagrangian X).mp h
    obtain ⟨i⟩ := a L.X e
    have t : fusionFPDim k (𝟙_ X.C) = fusionFPDim k L.X :=
      fusionFPDim_iso k ((Mon.forget _).mapIso i)
    rw [← d,← t,fusionFPDim_unit,one_pow]
  exact fun d => zero_of_units X ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp d)

end CatLib.Witt
