/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:47:10 +08:00
-/
module

public import CatLib.Modular.Realization
public import CatLib.Modular.BalancingRecognition
public import CatLib.Modular.DatumBalancing
public import CatLib.TensorCategory.Semisimple.MarkingRecognition
import CatLib.Modular.TwistComparison

/-! # Recognizing categorifications of modular data in a fixed category

A numbering is admissible exactly when it matches the integral structure
constants, the monodromy on all fusion spaces and the closed crossing on
each label. Duality and the remaining entries of the Hopf-link matrix
then follow from identities of the abstract datum.

This criterion works in positive characteristic as well. In that case
the test on integral coefficients is stronger than its reduction to the
ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {C : Type*}
    [Category* C] [BraidedFusionCategory k C] (D : ModularDatum k I) (e : I ≃ SimpleClass C)

/-- Tests on a fixed braided fusion category, with no chosen pivotal
structure and no assumed based-ring isomorphism. -/
structure MarkingConditions : Prop where
  /-- Integral structure constants agree with dimensions of fusion spaces. -/
  coefficients : CatLib.Categorification.MatchesCoefficients k D.based e
  /-- Double braiding on each fusion space has the prescribed eigenvalue. -/
  monodromy : BraidingTwist.MatchesMonodromy ((fun i => (D.T i)⁻¹) ∘ e.symm)
  /-- Closed crossings recover the prescribed dimension vector. -/
  dimensions : ∀ i, (↑(D.T i)⁻¹ : k) • crossingClosure (e i).rep ((e i).repᘁ) =
    D.S D.vacuum i • 𝟙 (𝟙_ C)

variable [IsAlgClosed k]
namespace MarkingConditions
variable {D e} (h : D.MarkingConditions e)

/-- The unique based-ring marking recovered from the integer coefficients. -/
def marking : CatLib.Categorification D.based k C :=
  CatLib.Categorification.ofCoefficients k D.based e h.coefficients

include h in
/-- The integral coefficient test recovers the unit and duals. Balancing
of the abstract datum gives the remaining numerical tests. -/
theorem matrices : RibbonMatrixConditions e D.vacuum D.S (fun i => (D.T i)⁻¹) := by
  refine ⟨h.marking.indices_unitClass D.vacuum_basis, ⟨?_, h.monodromy⟩, h.dimensions, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := e.surjective a
    have dual : e (D.based.dual i) = fusionDualClass k (e i) := h.marking.indices_dual k i
    rw [Function.comp_apply, Function.comp_apply, ← dual, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, D.T_dual]
  · intro i j
    rw [D.balancing]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.coefficients i j l, Int.cast_natCast, mul_assoc]
    rfl

/-- A category with the given labels that passes the three tests realizes
the full modular datum. -/
def categorification : D.Categorification C :=
  D.categorificationOfMarkedMatrices h.marking h.matrices.ribbon h.matrices.entries
    h.matrices.twist

@[simp] theorem categorification_indices : h.categorification.indices = e := rfl

end MarkingConditions

namespace Categorification
variable {D}

/-- The underlying marking of a categorification passes the tests. -/
theorem markingConditions (Q : D.Categorification C) : D.MarkingConditions Q.indices := by
  have h : RibbonMatrixConditions Q.indices D.vacuum D.S (fun i => (D.T i)⁻¹) :=
    RibbonMatrixConditions.of_entries Q.ribbon (ModularDimension.vacuum_label Q)
      Q.sMatrix_eq Q.twistScalar_eq
  exact ⟨Q.toCategorification.coeff_eq_finrank k, h.channels.monodromy, h.dimensions⟩

/-- In a fixed braided fusion category, the labels determine the ring
identification and the ribbon structure. -/
theorem ext_indices {Q R : D.Categorification C} (h : Q.indices = R.indices) : Q = R := by
  have e : Q.toCategorification = R.toCategorification :=
    CatLib.Categorification.ext_indices h
  have t : Q.ribbon = R.ribbon := by
    apply RibbonStructure.eq_of_twistScalar (k := k)
    intro a
    obtain ⟨i, rfl⟩ := Q.indices.surjective a
    rw [Q.twistScalar_eq, h, R.twistScalar_eq]
  cases Q
  cases R
  congr

end Categorification

/-- The full set of categorifications in a fixed category, including the
marking, is the set of numberings passing the three tests. -/
def markingEquiv : D.Categorification C ≃ {e : I ≃ SimpleClass C // D.MarkingConditions e} where
  toFun Q := ⟨Q.indices, Q.markingConditions⟩
  invFun e := e.property.categorification
  left_inv _ := by apply Categorification.ext_indices; rfl
  right_inv _ := rfl

/-- Exact recognition for a specified numbering. -/
theorem categorification_iff_channels :
    (∃ Q : D.Categorification C, Q.indices = e) ↔ D.MarkingConditions e := by
  refine ⟨?_, fun h => ⟨h.categorification, rfl⟩⟩
  rintro ⟨Q,rfl⟩
  exact Q.markingConditions

end CatLib.ModularDatum
