/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:23:55 +08:00
-/
module

public import CatLib.Models.RepD10.Models
public import CatLib.Models.RepD10.NormalForm
public import CatLib.FusionCategory.Grothendieck.MarkedTable

/-! # Recovering a dihedral associator from a marked fusion category

We first retain the order of the two doublets. Any trivalent bases
produce the same phase when their object labels agree with the marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- An identification of the fusion ring, with the two doublets ordered. -/
abbrev Marking (C : Type*) [Category* C] [FusionCategory ℂ C] :=
  Categorification RankFour.Model.repD10.table_laws.basedRingData ℂ C

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

theorem Marking.table (Q : Marking C) :
    categoryTable ℂ Q.indices = RankFour.Model.repD10.table :=
  RankFour.Model.repD10.table_laws.marking_table Q

theorem Marking.indices_unit (Q : Marking C) : Q.indices 0 = fusionUnitClass ℂ :=
  RankFour.Model.repD10.table_laws.marking_unit Q

/-- The distinguished simple objects in the matrix model have the prescribed rule. -/
def Presentation.marking (P : Presentation C) : Marking C :=
  (FusionTable.Realization.ofTable ℂ RankFour.Model.repD10.table_laws C
    (P.basis.classes P.generates) (by
      funext i j k
      rw [categoryTable,P.basis.classes_multiplicity P.generates,table])).identification

def tensorMarking (z : Root) : Marking (TensorModel z) :=
  (TensorModel.presentation z).marking

theorem Presentation.of_basis (P : Realization ℂ C N) (ε : 𝟙_ C ≅ P.X 0)
    (u : P.IsUnital 0 ε) (p : P.Generates) :
    ∃ R : Presentation C, R.basis.X = P.X ∧ (R.parameter : ℂ) = phase P.fSymbol := by
  have coh : FusionMat.Coherent N P.fSymbol P.fSymbolInv 0 :=
    ⟨P.fSymbol_supported, P.fSymbol_pentagon, P.fSymbol_isInverse, P.fSymbol_normalized u,
      unit_left, unit_right⟩
  obtain ⟨hz,g,hg,v⟩ := normalForm coh
  exact ⟨NormalForm.ofGauge (family := fun z : Root => symbol z)
    P u p ⟨_,hz⟩ hg v,rfl,rfl⟩

/-- Normal bases on the original representatives of all four simple classes. -/
theorem Marking.exists_presentation (Q : Marking C) :
    ∃ P : Presentation C, P.basis.X = fun a => (Q.indices a).rep := by
  have t (a b c) : fusionMultiplicity ℂ (Q.indices a).rep (Q.indices b).rep (Q.indices c).rep =
      if N a b c then 1 else 0 := by
    change categoryTable ℂ Q.indices a b c = _
    rw [Q.table, RepD10.table]
  obtain ⟨P, ε, u, p, obj⟩ := Realization.of_numbering (k := ℂ) Q.indices 0
    Q.indices_unit unit_left unit_right t
  obtain ⟨R,e,_⟩ := Presentation.of_basis P ε u p
  exact ⟨R,e.trans obj⟩

def Marking.presentation (Q : Marking C) := Q.exists_presentation.choose

theorem Marking.objects (Q : Marking C) (a : Fin 4) :
    Q.presentation.basis.X a = (Q.indices a).rep :=
  congrFun Q.exists_presentation.choose_spec a

/-- The invariant of the ordered pair of doublets. -/
def Marking.parameter (Q : Marking C) : Root := Q.presentation.parameter

/-- Recover the invariant from arbitrary trivalent bases with these objects. -/
theorem Marking.parameter_of_basis (Q : Marking C) (P : Realization ℂ C N)
    (i : ∀ a, Nonempty (P.X a ≅ (Q.indices a).rep)) :
    (Q.parameter : ℂ) = phase P.fSymbol := by
  obtain ⟨g,h⟩ := Q.presentation.basis.exists_gauge P (𝟭 C)
    (fun a => eqToIso (Q.objects a) ≪≫ (i a).some.symm)
  rw [Q.presentation.assoc] at h
  simpa only [parameter,phase_symbol,phase_gauge] using congrArg phase h

@[simp] theorem parameter_tensorMarking (z : Root) : (tensorMarking z).parameter = z := by
  let P := TensorModel.presentation z
  apply Subtype.ext
  have t := (tensorMarking z).parameter_of_basis P.basis
    (fun a => ⟨(P.basis.repIso P.generates a).symm⟩)
  rw [P.assoc,phase_symbol] at t
  exact t

theorem Marking.based_iff_parameter (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ Q.parameter = R.parameter := by
  constructor
  · rintro ⟨E,lin,⟨mon⟩,i⟩
    let := Functor.additive_of_preserves_binary_products E.functor
    obtain ⟨g,h⟩ := Q.presentation.basis.exists_gauge R.presentation.basis E.functor
      (fun a => E.functor.mapIso (eqToIso (Q.objects a)) ≪≫ (i a).some ≪≫ eqToIso (R.objects a).symm)
    rw [Q.presentation.assoc,R.presentation.assoc] at h
    exact Subtype.ext (gauge_iff.mp ⟨g,h.symm⟩).symm
  · intro e
    obtain ⟨E,lin,m,i⟩ := Q.presentation.tensor_equivalence R.presentation e
    refine ⟨E,lin,m,?_⟩
    intro a
    rw [← Q.objects,← R.objects]
    exact i a

theorem Marking.existsUnique_based (Q : Marking C) :
    ∃! z : Root, Q.BasedEquivalent (tensorMarking z) := by
  simp only [based_iff_parameter, parameter_tensorMarking]
  exact ⟨Q.parameter,rfl,fun _ h => h.symm⟩

end CatLib.RepD10
