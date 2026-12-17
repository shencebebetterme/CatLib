/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:01:23 +08:00
-/
module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeBClosure

/-! # Odd orthogonal WZW models with their normalized S-matrices and fusion coefficients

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

/-- The type B quantum-group construction at all levels. -/
def quantumB (n k : ℕ) (hn : 2 ≤ n := by omega) : Model (.B n hn) k :=
  ofSurvivingClosed (TypeB.closed hn k)

theorem quantumB_normalizedS (n k : ℕ) (hn : 2 ≤ n) :
    let t := DynkinType.B n hn
    let m := quantumB n k hn
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  (TypeB.closed hn k).alcove_normalizedS (TypeB.dimension hn _)

theorem quantumB_verlinde_finrank (n k : ℕ) (hn : 2 ≤ n)
    (a b c : Weight (DynkinType.B n hn) k) :
    let m := quantumB n k hn
    (DynkinType.B n hn).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeB.closed hn k).alcove_verlinde_finrank (TypeB.dimension hn _) a b c

end CatLib.WZW.Model
