/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:54:37 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorReconstruction
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.FusionCategory.Grothendieck.MarkedCoefficients
public import CatLib.FusionRing.Grading.UniversalGrading
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Associator schemes of finite based rings

For a positive integral basis `B` containing the unit, the active copies
of the channel `a b → c` are numbered by `0 ≤ i < B.coeff a b c`. The
matrix size bound and all equations depend only on the ring. An actual
categorification supplies its point and a labelled monoidal equivalence.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.30.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib
open CategoryTheory FusionMultiplicity

namespace PositiveBasis
variable {I : Type z} [Fintype I] [DecidableEq I] {A : Type*} [Ring A]
    (B : PositiveBasis I A) (h : B.IsUnital)

/-- Common slot bound `max(1, maxₐᵦᶜ Nᶜₐᵦ)`, computed from the basis alone. -/
def slotBound : ℕ :=
  max 1 (Finset.univ.sup fun p : I × I × I => (B.coeff p.1 p.2.1 p.2.2).toNat)

omit [DecidableEq I] in
theorem coeff_le_slotBound (a b c : I) : (B.coeff a b c).toNat ≤ B.slotBound :=
  le_trans (Finset.le_sup (f := fun p : I × I × I => (B.coeff p.1 p.2.1 p.2.2).toNat)
    (Finset.mem_univ (a,b,c))) (le_max_right _ _)

/-- The canonical rules of a finite unital positive basis, using the
initial segment of length `Nᶜₐᵦ` in the common index type. -/
def recouplingRules : Rules I (Fin B.slotBound) where
  unit := h.choose
  unitSlot := ⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  allows a b c i := decide (i.val < (B.coeff a b c).toNat)
  unit_left a c i := by
    by_cases e : a = c <;>
      simp [coeff,h.choose_spec,e,Fin.ext_iff]
  unit_right a c i := by
    by_cases e : a = c <;>
      simp [coeff,h.choose_spec,e,Fin.ext_iff]

/-- Each active multiplicity space has exactly the prescribed dimension. -/
theorem card_slots (a b c : I) :
    Fintype.card {i // (B.recouplingRules h).allows a b c i} = (B.coeff a b c).toNat := by
  let e : {i // (B.recouplingRules h).allows a b c i} ≃ Fin (B.coeff a b c).toNat :=
    { toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
      invFun := fun i => ⟨i.castLE (B.coeff_le_slotBound a b c),decide_eq_true i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

set_option backward.isDefEq.respectTransparency false in
/-- Every recoupling of the basis has the prescribed structure constants
in the homogeneous-line labelling. -/
theorem categoryRule_recoupling {k : Type z} [Field k] (D : (B.recouplingRules h).Recoupling k)
    (a b c : I) :
    categoryRule k D.Space (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b)
      (GradedVec.simpleClassEquiv k c) = (B.coeff a b c).toNat :=
  (D.categoryRule_simpleClassEquiv a b c).trans (B.card_slots h a b c)

end PositiveBasis

section Vacuum
variable {I : Type z} [Fintype I] [DecidableEq I] {A : Type*} [Ring A]

/-- In the canonical multiplicity slots, the channel `aᘁ ⊗ a → 𝟙` uses
precisely the slot `0` because the coefficient of the unit is one. -/
theorem BasedRingData.unique_vacuum (B : BasedRingData I A) (h : B.IsUnital)
    (a : I) (i : Fin B.slotBound) :
    (B.recouplingRules h).allows (B.dual a) a (B.recouplingRules h).unit i =
      decide (i = (B.recouplingRules h).unitSlot) := by
  have coeff := B.coeff_dual_unit h.choose_spec (B.dual a)
  rw [B.dual_involutive] at coeff
  simp [PositiveBasis.recouplingRules, coeff, Fin.ext_iff]

/-- Transfer duals along the labelled tensor equivalence to certify both
vacuum equations for the original associator. -/
def BasedRingData.rigidFormOfPresentation {k : Type z} [Field k] {C : Type*} [Category.{z} C]
    [FusionCategory k C] (B : BasedRingData I A) (h : B.IsUnital)
    (P : (B.recouplingRules h).Presentation k C) : (B.recouplingRules h).RigidForm k := by
  let := rigidCategoryOfEquivalence P.realization.toAdjunction
  exact P.recoupling.rigidForm B.dual B.dual_involutive (B.unique_vacuum h)

end Vacuum

namespace Categorification

variable {I : Type z} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] {B : BasedRingData I A}
    {k : Type z} [Field k] {C : Type*} [Category.{z} C] [FusionCategory k C]
    (Q : Categorification B k C)

variable [IsAlgClosed k]

/-- The canonical rules for the fixed based ring. The proof that the unit
is a basis vector comes from `Q`. Proof irrelevance makes the result
independent of the chosen categorification. -/
abbrev rules : Rules I (Fin B.slotBound) :=
  B.recouplingRules ⟨_,Q.basis_unitClass⟩

omit [IsAlgClosed k] in
theorem rules_eq (h : B.IsUnital) : Q.rules = B.recouplingRules h := rfl

theorem multiplicity_card (a b c : I) :
    fusionMultiplicity k (Q.indices a).rep (Q.indices b).rep (Q.indices c).rep =
      Fintype.card {i // Q.rules.allows a b c i} := by
  refine Eq.trans ?_ (B.card_slots ⟨_,Q.basis_unitClass⟩ a b c).symm
  rw [Q.coeff_eq_multiplicity]
  simp

/-- Label the homogeneous lines by the basis prescribed by `Q`. -/
def gradedPresentation : Q.rules.Presentation k C :=
  Q.rules.presentationOfMultiplicities k Q.indices (split_of_isAlgClosed C k) Q.multiplicity_card

/-- The normalized point of the recoupling scheme attached to a given
categorification `Q : Categorification B k C`. -/
def associator : Q.rules.Recoupling k := Q.gradedPresentation.recoupling

/-- The linear monoidal equivalence from the extracted category to `C`. -/
def associatorEquivalence : Q.associator.Space ≌ C := Q.gradedPresentation.realization

instance associatorEquivalence_linear : Q.associatorEquivalence.functor.Linear k :=
  Q.gradedPresentation.realization_linear

instance associatorEquivalence_monoidal : Q.associatorEquivalence.functor.Monoidal :=
  Q.gradedPresentation.realization_monoidal

/-- Pull duals back along the monoidal equivalence without changing the tensor product. -/
@[instance_reducible] def associatorRigid : RigidCategory Q.associator.Space :=
  rigidCategoryOfEquivalence Q.associatorEquivalence.toAdjunction

/-- The rigid form has exactly the extracted associator. Transfer duals from the
given categorification before evaluating the vacuum entries. -/
def rigidRecoupling : Q.rules.RigidForm k :=
  B.rigidFormOfPresentation ⟨_,Q.basis_unitClass⟩ Q.gradedPresentation

/-- Fusion structure retaining the graded category's existing abelian structure. -/
@[instance_reducible] def associatorFusion : FusionCategory k Q.associator.Space := by
  letI := Q.associatorRigid
  exact FusionCategory.ofExisting k Q.associator.Space

/-- The equivalence realizes the original based-ring identification. -/
def associatorEquivalenceLineIso (i : I) :
    Q.associatorEquivalence.functor.obj (GradedVec.line k i) ≅ (Q.indices i).rep :=
  Q.rules.presentationOfSimplesLineIso k Q.indices (split_of_isAlgClosed C k)
    (Q.rules.unit_eq_of_multiplicities k Q.indices Q.multiplicity_card) Q.multiplicity_card i

/-- Every categorification of the fixed ring occurs, with its original
simple labels, among the points of the common associator scheme. -/
theorem exists_recoupling (h : B.IsUnital) :
    ∃ (D : (B.recouplingRules h).Recoupling k) (E : D.Space ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (Q.indices i).rep) :=
  ⟨Q.associator,Q.associatorEquivalence,Q.gradedPresentation.realization_linear,
    ⟨Q.gradedPresentation.realization_monoidal⟩,fun i => ⟨Q.associatorEquivalenceLineIso i⟩⟩

end Categorification
end CatLib
