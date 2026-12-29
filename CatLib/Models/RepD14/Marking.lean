/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:17:27 +08:00
-/
module

public import CatLib.Models.RepD14.Models
public import CatLib.Models.RepD14.NormalForm
public import CatLib.FusionCategory.FSymbol.MarkedClassification

/-! # Recovering a dihedral associator from a marked fusion category

We first retain the order of the three doublets. Any trivalent bases
produce the same phase when their object labels agree with the marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- An identification of the fusion ring, with the three doublets ordered. -/
abbrev Marking (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  Categorification (RankFive.table_laws .repD14).basedRingData ℂ C

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

theorem Marking.table (Q : Marking C) :
    categoryTable ℂ Q.indices = RankFive.table .repD14 :=
  (RankFive.table_laws .repD14).marking_table Q

theorem Marking.indices_unit (Q : Marking C) : Q.indices 0 = fusionUnitClass ℂ :=
  (RankFive.table_laws .repD14).marking_unit Q

/-- The dihedral numerical classification with its marked invariant. -/
theorem classification : MarkedClassification (RankFive.table_laws .repD14) N
    symbol phase (fun z => z ^ 7 = 1) :=
  ⟨table,unit_left,unit_right,normalForm,phase_gauge,phase_symbol⟩

/-- The distinguished simple objects in the matrix model have the prescribed rule. -/
def Presentation.marking (P : Presentation C) : Marking C := classification.marking P

def tensorMarking (z : Root) : Marking (TensorModel z) :=
  (TensorModel.presentation z).marking

theorem Presentation.of_basis (P : Realization ℂ C N) (ε : 𝟙_ C ≅ P.X 0)
    (u : P.IsUnital 0 ε) (p : P.Generates) :
    ∃ R : Presentation C, R.basis.X = P.X ∧ (R.parameter : ℂ) = phase P.fSymbol :=
  classification.of_basis P ε u p

/-- Normal bases on the original simple representatives. -/
theorem Marking.exists_presentation (Q : Marking C) :
    ∃ P : Presentation C, P.basis.X = fun a => (Q.indices a).rep :=
  classification.exists_presentation Q

def Marking.presentation (Q : Marking C) := classification.presentation Q

theorem Marking.objects (Q : Marking C) (a : Label) :
    Q.presentation.basis.X a = (Q.indices a).rep := classification.objects Q a

/-- The invariant of the ordered doublets. -/
def Marking.parameter (Q : Marking C) : Root := Q.presentation.parameter

/-- Recover the invariant from arbitrary trivalent bases with these objects. -/
theorem Marking.parameter_of_basis (Q : Marking C) (P : Realization ℂ C N)
    (i : ∀ a, Nonempty (P.X a ≅ (Q.indices a).rep)) :
    (Q.parameter : ℂ) = phase P.fSymbol :=
  classification.parameter_of_basis Q P i

@[simp] theorem parameter_tensorMarking (z : Root) : (tensorMarking z).parameter = z :=
  classification.parameter_marking (TensorModel.presentation z)

theorem Marking.based_iff_parameter (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ Q.parameter = R.parameter :=
  classification.based_iff Q R

theorem Marking.existsUnique_based (Q : Marking C) :
    ∃! z : Root, Q.BasedEquivalent (tensorMarking z) := by
  simp only [based_iff_parameter, parameter_tensorMarking]
  exact ⟨Q.parameter,rfl,fun _ h => h.symm⟩

end CatLib.RepD14
