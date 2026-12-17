/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:48 +08:00
-/
module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeDClosure

/-! # Even orthogonal WZW models with their normalized S-matrices and fusion coefficients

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

/-- The type D quantum-group construction at all levels. -/
def quantumD (n k : ℕ) (hn : 4 ≤ n := by omega) : Model (.D n hn) k :=
  ofSurvivingClosed (TypeD.closed hn k)

theorem quantumD_normalizedS (n k : ℕ) (hn : 4 ≤ n) :
    let t := DynkinType.D n hn
    let m := quantumD n k hn
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  (TypeD.closed hn k).alcove_normalizedS (TypeD.dimension hn _)

theorem quantumD_verlinde_finrank (n k : ℕ) (hn : 4 ≤ n)
    (a b c : Weight (DynkinType.D n hn) k) :
    let m := quantumD n k hn
    (DynkinType.D n hn).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeD.closed hn k).alcove_verlinde_finrank (TypeD.dimension hn _) a b c

end CatLib.WZW.Model
