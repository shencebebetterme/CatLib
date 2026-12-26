/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:12:29 +08:00
-/
module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.TypeE6Closure
public import CatLib.Modular.WZW.TypeE7Closure
public import CatLib.Modular.WZW.TypeE8Final
public import CatLib.Modular.WZW.TypeFClosure
public import CatLib.Modular.WZW.TypeGClosure

/-! # Exceptional WZW models with their normalized S-matrices and fusion coefficients

The normalizing scalar is the vacuum entry of the Kac–Peterson matrix.
The unnormalized pairing is the double-braiding trace in the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Model
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The G₂ quantum-group construction at all levels. -/
def quantumG2 (k : ℕ) : Model (.G₂) k :=
  ofSurvivingClosed (TypeG.closed k)

theorem quantumG2_normalizedS (k : ℕ) :
    let t := DynkinType.G₂
    let m := quantumG2 k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  ofSurvivingClosed_normalizedS (TypeG.closed k) (TypeG.dimension _)

theorem quantumG2_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.G₂) k) :
    let m := quantumG2 k
    (DynkinType.G₂).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  ofSurvivingClosed_verlinde_finrank (TypeG.closed k) (TypeG.dimension _) a b c

/-- The F₄ quantum-group construction at all levels. -/
def quantumF4 (k : ℕ) : Model (.F₄) k :=
  ofSurvivingClosed (TypeF.closed k)

theorem quantumF4_normalizedS (k : ℕ) :
    let t := DynkinType.F₄
    let m := quantumF4 k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  ofSurvivingClosed_normalizedS (TypeF.closed k) (TypeF.dimension _)

theorem quantumF4_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.F₄) k) :
    let m := quantumF4 k
    (DynkinType.F₄).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  ofSurvivingClosed_verlinde_finrank (TypeF.closed k) (TypeF.dimension _) a b c

/-- The E₆ quantum-group construction at all levels. -/
def quantumE6 (k : ℕ) : Model (.E₆) k :=
  ofSurvivingClosed (TypeE6.closed k)

theorem quantumE6_normalizedS (k : ℕ) :
    let t := DynkinType.E₆
    let m := quantumE6 k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  ofSurvivingClosed_normalizedS (TypeE6.closed k) (TypeE6.dimension _)

theorem quantumE6_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.E₆) k) :
    let m := quantumE6 k
    (DynkinType.E₆).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  ofSurvivingClosed_verlinde_finrank (TypeE6.closed k) (TypeE6.dimension _) a b c

/-- The E₇ quantum-group construction at all levels. -/
def quantumE7 (k : ℕ) : Model (.E₇) k :=
  ofSurvivingClosed (TypeE7.closed k)

theorem quantumE7_normalizedS (k : ℕ) :
    let t := DynkinType.E₇
    let m := quantumE7 k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  ofSurvivingClosed_normalizedS (TypeE7.closed k) (TypeE7.dimension _)

theorem quantumE7_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.E₇) k) :
    let m := quantumE7 k
    (DynkinType.E₇).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  ofSurvivingClosed_verlinde_finrank (TypeE7.closed k) (TypeE7.dimension _) a b c

/-- The E₈ quantum-group construction at all levels.
The singleton constructor `quantumE8` continues to denote the level-one model. -/
def quantumE8At (k : ℕ) : Model (.E₈) k :=
  ofSurvivingClosed (TypeE8.closed k)

theorem quantumE8At_normalizedS (k : ℕ) :
    let t := DynkinType.E₈
    let m := quantumE8At k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  ofSurvivingClosed_normalizedS (TypeE8.closed k) (TypeE8.dimension _)

theorem quantumE8At_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.E₈) k) :
    let m := quantumE8At k
    (DynkinType.E₈).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  ofSurvivingClosed_verlinde_finrank (TypeE8.closed k) (TypeE8.dimension _) a b c

end CatLib.WZW.Model
