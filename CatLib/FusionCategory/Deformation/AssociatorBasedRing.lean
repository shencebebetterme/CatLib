/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:54:37 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorReconstruction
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
namespace CatLib
open CategoryTheory FusionMultiplicity

namespace PositiveBasis
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A]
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

end PositiveBasis

namespace Categorification

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] {B : BasedRingData I A}
    {k : Type} [Field k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (Q : Categorification B k C)

omit [Fintype I] [DecidableEq I] in
/-- The labelled tensor unit is the basis vector representing `1`. -/
theorem basis_unitClass : B.basis (Q.indices.symm (fusionUnitClass k)) = 1 := by
  apply Q.ringEquiv.injective
  rw [Q.on_basis,Equiv.apply_symm_apply,GrothendieckRing.of_iso (fusionUnitClassRepIso k),
    GrothendieckRing.of_unit,map_one]

variable [IsAlgClosed k]

omit [DecidableEq I] in
/-- The based-ring equivalence identifies the integral coefficient of `c`
in `a b` with the dimension of `Hom(c, a ⊗ b)` in the given category. -/
theorem coeff_eq_multiplicity (a b c : I) :
    B.coeff a b c =
      (fusionMultiplicity k (Q.indices a).rep (Q.indices b).rep (Q.indices c).rep : ℤ) := by
  classical
  let := Fintype.ofEquiv I Q.indices
  let f := Q.ringEquiv.trans (grothendieckFusionEquiv k)
  have hf (i : I) : f (B.basis i) = fusionClassBasis k (Q.indices i) := by
    simp [f,Q.on_basis,grothendieckFusionEquiv_of,fusionObjectClass_rep]
  have he : B.basis.coord c = ((fusionClassBasis k).coord (Q.indices c)).comp
      f.toAddEquiv.toIntLinearEquiv.toLinearMap := by
    apply B.basis.ext
    intro i
    change B.basis.repr (B.basis i) c =
      (fusionClassBasis k).repr (f (B.basis i)) (Q.indices c)
    rw [hf]
    simp [Finsupp.single_apply]
  have eq := DFunLike.congr_fun he (B.basis a * B.basis b)
  change B.coeff a b c = (fusionClassBasis k).repr (f (B.basis a * B.basis b)) (Q.indices c) at eq
  rw [map_mul,hf,hf,fusionClassBasis_mul_coeff] at eq
  exact eq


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

/-- Pull duals back along the monoidal equivalence, retaining the graded
category's existing tensor product, linearity and abelian structure. -/
@[instance_reducible] def associatorFusion : FusionCategory k Q.associator.Space := by
  letI := rigidCategoryOfEquivalence Q.associatorEquivalence.toAdjunction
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
