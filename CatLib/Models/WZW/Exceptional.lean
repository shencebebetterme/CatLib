module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.AlcoveVerlinde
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
  (TypeG.closed k).alcove_normalizedS (TypeG.dimension _)

theorem quantumG2_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.G₂) k) :
    let m := quantumG2 k
    (DynkinType.G₂).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeG.closed k).alcove_verlinde_finrank (TypeG.dimension _) a b c

/-- The F₄ quantum-group construction at all levels. -/
def quantumF4 (k : ℕ) : Model (.F₄) k :=
  ofSurvivingClosed (TypeF.closed k)

theorem quantumF4_normalizedS (k : ℕ) :
    let t := DynkinType.F₄
    let m := quantumF4 k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  (TypeF.closed k).alcove_normalizedS (TypeF.dimension _)

theorem quantumF4_verlinde_finrank (k : ℕ)
    (a b c : Weight (DynkinType.F₄) k) :
    let m := quantumF4 k
    (DynkinType.F₄).verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  (TypeF.closed k).alcove_verlinde_finrank (TypeF.dimension _) a b c

end CatLib.WZW.Model
