/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:34:30 +08:00
-/
module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeADimension
public import CatLib.Modular.WZW.TypeCClosure

/-! # Classical WZW models with their normalized S-matrices and fusion coefficients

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

/-- The symplectic quantum-group category for any rank at least two. -/
def quantumC (n k : ℕ) (hn : 2 ≤ n := by omega) : Model (.C n hn) k :=
  ofSurvivingClosed (TypeC.closed hn k)

theorem quantumA_normalizedS (n k : ℕ) [NeZero n] :
    let t := DynkinType.A n (NeZero.pos n)
    let m := quantumA n k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  (TypeA.closed (NeZero.pos n) k).alcove_normalizedS (TypeA.dimension (NeZero.pos n) _)

theorem quantumA_verlinde_finrank (n k : ℕ) [NeZero n]
    (a b c : Weight (DynkinType.A n (NeZero.pos n)) k) :
    let m := quantumA n k
    (DynkinType.A n (NeZero.pos n)).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeA.closed (NeZero.pos n) k).alcove_verlinde_finrank (TypeA.dimension (NeZero.pos n) _) a b c

theorem quantumC_normalizedS (n k : ℕ) (hn : 2 ≤ n) :
    let t := DynkinType.C n hn
    let m := quantumC n k hn
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  (TypeC.closed hn k).alcove_normalizedS (TypeC.dimension hn _)

theorem quantumC_verlinde_finrank (n k : ℕ) (hn : 2 ≤ n)
    (a b c : Weight (DynkinType.C n hn) k) :
    let m := quantumC n k hn
    (DynkinType.C n hn).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeC.closed hn k).alcove_verlinde_finrank (TypeC.dimension hn _) a b c

end CatLib.WZW.Model
