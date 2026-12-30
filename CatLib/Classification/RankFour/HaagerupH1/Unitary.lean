/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:14 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Classification
public import CatLib.FusionCategory.Grothendieck.UnitaryEquivalence
public import CatLib.Models.Haagerup.Unitary
public import CatLib.FusionCategory.Grothendieck.UnitaryRecognition

/-! # The unitary Haagerup form and its nonunitarizable conjugate -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws
variable (P : Realization ℂ L)

open DaggerCategory
universe u v

theorem unitary_of_pseudoUnitary (p : IsPseudoUnitary P.C) :
    Nonempty (GradedHilbert.UnitaryModel P.C) :=
  Haagerup.h1Unitary.of_perronCount_one pseudoUnitary_count.{1,0} P p

theorem unitaryModel_iff :
    Nonempty (GradedHilbert.UnitaryModel P.C) ↔ IsPseudoUnitary P.C :=
  ⟨fun ⟨U⟩ => U.pseudoUnitary,unitary_of_pseudoUnitary P⟩

theorem unitarizable_iff {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Model.haagerupH1.Represents C) :
    Nonempty (GradedHilbert.UnitaryModel C) ↔ IsPseudoUnitary C := by
  obtain ⟨e,t⟩ := h.numbering
  exact unitaryModel_iff (Realization.ofTable ℂ L C e t)

theorem unitary_count :
    Nat.card (Quotient (UnitaryRealization.tensorSetoid.{u,v} L)) = 1 :=
  (Nat.card_congr (UnitaryRealization.perronEquiv L unitary_of_pseudoUnitary)).trans
    pseudoUnitary_count

private theorem perron_dimension :
    (Model.haagerupH1.table.globalFPDim : ℂ) =
      15 + 9 * (((1 + Real.sqrt 13)/2 : ℝ) : ℂ) := by
  norm_num [FusionTable.globalFPDim,Model.haagerup_character.fpDim_eq,
    Model.haagerupDims,Fin.sum_univ_four,Matrix.cons_val]
  have t : (Real.sqrt 13 : ℂ) ^ 2 = 13 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  linear_combination 3/4*t

/-- The positive quadratic root singles out the unitary form. -/
theorem unitary_loop_iff :
    Nonempty (GradedHilbert.UnitaryModel P.C) ↔
      loopScalar P = (((1 + Real.sqrt 13)/2 : ℝ) : ℂ) := by
  rw [unitaryModel_iff,P.pseudoUnitary_iff,global_dimension,perron_dimension,
    add_right_inj]
  exact mul_right_inj' (by norm_num)

/-- Among all tensor forms of H₁, precisely the pseudo-unitary one
is tensor equivalent to the marked unitary bimodule model. -/
theorem based_iff_pseudoUnitary (U : UnitaryRealization L) :
    P.identification.BasedEquivalent U.identification ↔ IsPseudoUnitary P.C := by
  rw [based_iff P U.toRealization,← same_dimension_iff,U.global_dimension,P.pseudoUnitary_iff]

/-- The equivalence of two unitary realizations can be chosen dagger
preserving with unitary tensorators and unitary label comparisons. -/
theorem unitary_equivalence (U : UnitaryRealization L) (V : UnitaryRealization L) :
    ∃ (G : U.C ⥤ V.C) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G ∧
      ∀ i, ∃ u : G.obj (U.labels i).rep ≅ (V.labels i).rep, dagger u.hom = u.inv :=
  U.unitary_of_based V ((based_iff_pseudoUnitary U.toRealization V).mpr (Unitary.pseudoUnitary U.C))

namespace Parameter

def other (p : Parameter) : Parameter where
  a := 1 - p.a
  sq := by linear_combination p.sq

theorem distinct (p : Parameter) : p ≠ p.other := by
  intro e
  have h : p.a = 1 - p.a := congrArg Parameter.a e
  have z : (13 : ℂ) = 0 := by linear_combination (2*p.a-1)*h - 4*p.sq
  norm_num at z

theorem dichotomy (p q : Parameter) : q = p ∨ q = p.other := by
  have z : (q.a-p.a) * (q.a-(1-p.a)) = 0 := by linear_combination q.sq - p.sq
  exact (mul_eq_zero.mp z).imp (fun t => Parameter.ext (sub_eq_zero.mp t))
    (fun t => Parameter.ext (sub_eq_zero.mp t))

end Parameter

/-- The second form is on the same bimodule model with the other embedding
of its real quadratic field. -/
def otherForm : Realization.{1,0} ℂ L :=
  representative (parameter Haagerup.h1Unitary.toRealization).other

theorem other_loop :
    loopScalar otherForm = (((1 - Real.sqrt 13)/2 : ℝ) : ℂ) := by
  have e := (unitary_loop_iff Haagerup.h1Unitary.toRealization).mp
    (unitary_of_pseudoUnitary _ (Unitary.pseudoUnitary _))
  change (parameter otherForm).a = _
  rw [otherForm,parameter_representative]
  change 1 - loopScalar Haagerup.h1Unitary.toRealization = _
  rw [e]
  push_cast
  ring

theorem other_not_pseudoUnitary : ¬ IsPseudoUnitary otherForm.C := by
  rw [← based_iff_pseudoUnitary otherForm Haagerup.h1Unitary,
    based_parameter_iff otherForm Haagerup.h1Unitary.toRealization,otherForm,
    parameter_representative]
  exact (Parameter.distinct _).symm

theorem other_not_unitary (U : UnitaryRealization L) :
    ¬ IsTensorEquivalent ℂ otherForm.C U.C :=
  fun h => other_not_pseudoUnitary ((based_iff_pseudoUnitary _ U).mp ((based_iff _ _).mpr h))

/-- Every realization is identified with exactly one of the two named models.
The label-preserving equivalence to the second one is forced by failure of
pseudo-unitarity. -/
theorem based_other_iff :
    P.identification.BasedEquivalent otherForm.identification ↔ ¬ IsPseudoUnitary P.C := by
  rw [← based_iff_pseudoUnitary P Haagerup.h1Unitary,
    based_parameter_iff P Haagerup.h1Unitary.toRealization,based_parameter_iff,
    otherForm,parameter_representative]
  exact ⟨fun h g => Parameter.distinct _ (g.symm.trans h),
    fun h => (Parameter.dichotomy _ _).resolve_left h⟩

theorem other_dimension :
    TensorCategory.globalDim ℂ otherForm.C =
      39 - (Model.haagerupH1.table.globalFPDim : ℂ) := by
  rw [← Haagerup.h1Unitary.global_dimension,dimension_parameter otherForm,
    dimension_parameter Haagerup.h1Unitary.toRealization,otherForm,parameter_representative]
  dsimp [Parameter.other,Parameter.toDimension]
  ring

end CatLib.RankFour.HaagerupH1
