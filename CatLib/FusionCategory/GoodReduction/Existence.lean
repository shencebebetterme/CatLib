/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:04 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBasedRing
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.FusionCategory.GoodReduction.Recoupling
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.Grading.UniversalGrading

/-! # Rigid presentations and finiteness of bad primes

Every fusion category over an algebraically closed field admits a
presentation by finite recoupling matrices including the two duality
equations. In characteristic zero one such presentation specializes
outside a finite set of primes. The reduction notion uses a common
finite type ring, without specifying a p-adic embedding.

See Etingof and Gelaki, *Reductions of tensor categories modulo primes*,
Proposition 2.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A]
    {B : BasedRingData I A}

/-- In the canonical multiplicity slots, the channel `aᘁ ⊗ a → 𝟙` uses
precisely the slot `0` because the coefficient of the unit is one. -/
theorem BasedRingData.unique_vacuum (B : BasedRingData I A) (h : B.IsUnital)
    (a : I) (i : Fin B.slotBound) :
    (B.recouplingRules h).allows (B.dual a) a (B.recouplingRules h).unit i =
      decide (i = (B.recouplingRules h).unitSlot) := by
  have coeff := B.coeff_dual_unit h.choose_spec (B.dual a)
  rw [B.dual_involutive] at coeff
  simp [PositiveBasis.recouplingRules, coeff, Fin.ext_iff]

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C]
    [FusionCategory k C]

/-- Extract a rigid presentation of `C` realizing the given marking
`B ≃ K₀(C)`. Rigidity transfers along the tensor equivalence and forces
the vacuum equations for the original, unmodified associator. -/
def Categorification.recouplingPresentation (Q : Categorification B k C) :
    RecouplingPresentation k C := by
  let := rigidCategoryOfEquivalence Q.associatorEquivalence.toAdjunction
  exact {
    I := I
    M := Fin B.slotBound
    rules := Q.rules
    form := Q.associator.rigidForm B.dual B.dual_involutive
      (B.unique_vacuum ⟨_,Q.basis_unitClass⟩)
    equiv := Q.associatorEquivalence
    linear := Q.associatorEquivalence_linear
    monoidal := Q.associatorEquivalence_monoidal }

/-- The tensor equivalence of the extracted presentation sends the
homogeneous line in degree `i` to a representative of `Q.indices i`. -/
def Categorification.recouplingPresentationLineIso (Q : Categorification B k C) (i : I) :
    Q.recouplingPresentation.equiv.functor.obj (GradedVec.line k i) ≅ (Q.indices i).rep :=
  Q.associatorEquivalenceLineIso i

/-- A realization of the marked ring has the same multiplication as
any other rigid form on the canonical rules, even across characteristics. -/
theorem Categorification.table_eq_of_rigidForm (Q : Categorification B k C)
    {K : Type} [Field K] (D : Q.rules.RigidForm K) {n : ℕ} (e : Fin n ≃ I) :
    categoryTable k (e.trans Q.indices) = categoryTable K (D.data.numbering e) := by
  funext a b c
  rw [Rules.Recoupling.categoryTable_numbering]
  exact Q.multiplicity_card (e a) (e b) (e c)

/-- One finite type form of the given associator works at every prime
outside the divisors of `m ≠ 0`. Each geometric fiber is a fusion
category with the same table as `C` in every ordering of its labels. -/
theorem Categorification.specialize_away_from [CharZero k] (Q : Categorification B k C) :
    ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (D : Q.rules.RigidForm T),
      D.map T.val.toRingHom = Q.recouplingPresentation.form ∧
      ∃ m : ℤ, m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ m →
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (f : T →+* L),
          let K := AlgebraicClosure L
          let F := D.map ((algebraMap L K).comp f)
          Nonempty (FusionCategory K F.Space) ∧ ∀ {n : ℕ} (e : Fin n ≃ I),
            categoryTable k (e.trans Q.indices) = categoryTable K (F.data.numbering e) := by
  obtain ⟨T,fg,D,eq,m,nz,h⟩ := Q.recouplingPresentation.form.good_away_from
  refine ⟨T,fg,D,eq,m,nz,?_⟩
  intro p hp nd
  obtain ⟨L,field,fin,ch,⟨f⟩⟩ := h p hp nd
  let F := D.map ((algebraMap L (AlgebraicClosure L)).comp f)
  exact ⟨L,field,fin,ch,f,⟨F.fusion⟩,fun e => Q.table_eq_of_rigidForm F e⟩

variable (k C)

/-- Number the simple classes and realize `C ≌ P.form.Space` using
its own Grothendieck table. No marking is required as input. -/
def FusionCategory.recouplingPresentation : RecouplingPresentation k C := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact (categoryTableCategorification k (Fintype.equivFin (SimpleClass C)).symm).recouplingPresentation

/-- The primes `p` without a rigid recoupling reduction of `C` form a
finite set. The generic fiber is linearly tensor equivalent to `C`. -/
theorem FusionCategory.finite_bad_recoupling_primes [CharZero k] :
    {p : ℕ | p.Prime ∧ ¬ HasRecouplingReduction k C p}.Finite :=
  CatLib.finite_bad_recoupling_primes k C (FusionCategory.recouplingPresentation k C)

end CatLib
