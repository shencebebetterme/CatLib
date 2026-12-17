/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:05:49 +08:00
-/
module

public import CatLib.Models.WZW.A1Matrix
public import CatLib.Modular.WZW.Fusion
public import CatLib.Modular.WZW.GlobalDimension

/-! # Verlinde coefficients of the rank-one and vacuum models

The link computation in rank one identifies the normalized Fourier
matrix with the matrix of the ribbon category. For the vacuum theories,
positivity fixes the unique matrix entry to one. In each case the WZW
structure constants are the ranks of the actual intertwiner spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace A1
variable (k : ℕ)

theorem labels_vacuum : labels k (Weight.vacuum _ _) = fusionUnitClass ℂ := rfl

/-- The all-type Kac–Peterson formula recovers the truncated
Clebsch–Gordan rule for every pair of rank-one labels. -/
theorem verlinde (a b c : Label k) :
    (DynkinType.A 1).verlinde k a b c =
      (SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) : ℂ) := by
  rw [(DynkinType.A 1).categorical_verlinde k (RibbonCategory.ribbon (C := Category k))
    (labels k) (labels_vacuum k) _ (hopfLink_normalizedS k)]
  exact congrArg Nat.cast
    (congrFun (congrFun (congrFun (SlTwo.SU2.data k).categoryTable_eq
      (Weight.equivA1 k a)) (Weight.equivA1 k b)) (Weight.equivA1 k c))

theorem verlinde_finrank (a b c : Label k) :
    (DynkinType.A 1).verlinde k a b c =
      (Module.finrank ℂ (line k c ⟶ line k a ⊗ line k b) : ℂ) := by
  rw [multiplicity, verlinde]

theorem labels_charge (a : Label k) :
    labels k ((DynkinType.A 1).charge k a) = fusionDualClass ℂ (labels k a) :=
  (DynkinType.A 1).categorical_charge k (RibbonCategory.ribbon (C := Category k))
    (labels k) (labels_vacuum k) _ (hopfLink_normalizedS k) a

end A1

/-- A vacuum-only WZW theory has normalized matrix `[1]`. -/
theorem DynkinType.normalizedS_singleton (t : DynkinType) (k : ℕ)
    [Subsingleton (Weight t k)] (a b : Weight t k) :
    t.normalizedS k a b = 1 := by
  let v := Weight.vacuum t k
  have d : t.globalDimension k = 1 := by
    rw [globalDimension, Finset.sum_eq_single v
      (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim) (by simp)]
    simp [v]
  have e := t.globalDimension_mul k
  rw [d, one_mul] at e
  have h : t.vacuumEntry k v = 1 := (sq_eq_one_iff.mp e).resolve_right
    (by have := t.vacuumEntry_pos k v; unfold v at *; linarith)
  rw [Subsingleton.elim a v, Subsingleton.elim b v, t.normalizedS_vacuum, h, Complex.ofReal_one]

namespace LevelZero
variable (t : DynkinType)

theorem hopfLink_normalizedS (a b : Label t) :
    (RibbonCategory.ribbon (C := Category t)).sMatrix ℂ (labels t a) (labels t b) =
      t.normalizedS 0 a b := by
  rw [sMatrix_eq, t.normalizedS_singleton]

theorem verlinde_finrank (a b c : Label t) :
    t.verlinde 0 a b c = (Module.finrank ℂ (line t c ⟶ line t a ⊗ line t b) : ℂ) := by
  rw [Subsingleton.elim a (Weight.vacuum t 0), t.verlinde_vacuum, ite_eq_left (Subsingleton.elim b c)]
  change 1 = (Module.finrank ℂ (SlTwo.SU2.line 0 0 ⟶ SlTwo.SU2.line 0 0 ⊗ SlTwo.SU2.line 0 0) : ℂ)
  rw [SlTwo.SU2.multiplicity, show SlTwo.fusion 0 0 0 0 = 1 by decide, Nat.cast_one]

theorem trace_line_qdim (a : Label t) :
    ((RibbonCategory.ribbon (C := Category t)).trace (𝟙 (line t a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (Category t)) := by
  rw [trace_line, Subsingleton.elim a (Weight.vacuum t 0), Weight.qdim_vacuum,
    Complex.ofReal_one, one_smul]

end LevelZero

namespace E8LevelOne

theorem hopfLink_normalizedS (a b : Label) :
    (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
      DynkinType.E₈.normalizedS 1 a b := by
  have : Subsingleton Label := ⟨fun i j => (eq_vacuum i).trans (eq_vacuum j).symm⟩
  rw [sMatrix_eq, DynkinType.normalizedS_singleton]

theorem verlinde_finrank (a b c : Label) :
    DynkinType.E₈.verlinde 1 a b c = (Module.finrank ℂ (line c ⟶ line a ⊗ line b) : ℂ) := by
  rw [eq_vacuum a, DynkinType.verlinde_vacuum, ite_eq_left ((eq_vacuum b).trans (eq_vacuum c).symm)]
  change 1 = (Module.finrank ℂ (SlTwo.SU2.line 0 0 ⟶ SlTwo.SU2.line 0 0 ⊗ SlTwo.SU2.line 0 0) : ℂ)
  rw [SlTwo.SU2.multiplicity, show SlTwo.fusion 0 0 0 0 = 1 by decide, Nat.cast_one]

theorem trace_line_qdim (a : Label) :
    ((RibbonCategory.ribbon (C := Category)).trace (𝟙 (line a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ Category) := by
  rw [trace_line, eq_vacuum a, Weight.qdim_vacuum, Complex.ofReal_one, one_smul]

end E8LevelOne
end CatLib.WZW
