/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:20:56 +08:00
-/
module

public import CatLib.Models.WZW.Alcove
public import CatLib.Modular.WZW.AllTypes

/-! # The labelled quantum-group WZW model at arbitrary type and level

The categorical S-matrix has vacuum entry one. Multiplying it by the
vacuum entry of the normalized Kac–Peterson matrix identifies the two
matrices in the original Dynkin labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The quantum-group construction with alcove-labelled simple objects
and their conformal twists. -/
def quantumModel (t : DynkinType) (k : ℕ) : Model t k :=
  Model.ofSurvivingClosed (t.survivingClosed k)

/-- The WZW modular tensor category for a simple Dynkin type and a level. -/
abbrev W (g : DynkinType) (k : ℕ) := (quantumModel g k).C

theorem quantumModel_labels_vacuum (t : DynkinType) (k : ℕ) :
    (quantumModel t k).labels (Weight.vacuum t k) = fusionUnitClass ℂ :=
  (t.survivingClosed k).alcoveLabels_vacuum

theorem quantumModel_normalizedS (t : DynkinType) (k : ℕ) :
    let m := quantumModel t k
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  Model.ofSurvivingClosed_normalizedS (t.survivingClosed k) (t.quantum_dimension _)

/-- The categorical dimensions of the labelled simples are given by the Weyl sine product. -/
theorem quantumModel_qdim (t : DynkinType) (k : ℕ) (a : Weight t k) :
    let m := quantumModel t k
    FusionCenter.ribbonSimpleDimensionOver ℂ (RibbonCategory.ribbon (C := m.C)) (m.labels a) =
      (a.qdim : ℂ) :=
  t.categorical_qdim k (RibbonCategory.ribbon (C := W t k))
    (quantumModel t k).labels (quantumModel_labels_vacuum t k) _
    (fun i j => congrFun (congrFun (quantumModel_normalizedS t k) i) j) a

/-- Charge conjugation is categorical duality on the simple classes. -/
theorem quantumModel_labels_charge (t : DynkinType) (k : ℕ) (a : Weight t k) :
    let m := quantumModel t k
    m.labels (t.charge k a) = fusionDualClass ℂ (m.labels a) :=
  (t.survivingClosed k).alcove_labels_charge (t.quantum_dimension _) a

theorem quantumModel_verlinde_finrank (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    let m := quantumModel t k
    t.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.ofSurvivingClosed_verlinde_finrank (t.survivingClosed k) (t.quantum_dimension _) a b c

end CatLib.WZW
