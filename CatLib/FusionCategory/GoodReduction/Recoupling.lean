/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:36:25 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.NumberTheory.FiniteTypeReduction

/-! # Reduction of fusion categories presented by recoupling matrices

A single coefficient ring and a single pair of associator matrices
work for all but finitely many primes. The two tensor categories have
the same multiplicity slots. Both are rigid by the vacuum equations.

This is specialization of a common finite type model, in the spirit of
Etingof and Gelaki, *Reductions of tensor categories modulo primes*, §2.
The models here are not required to come with a chosen p-adic embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity

namespace FusionMultiplicity.Rules.RigidForm
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

/-- A common form inside the given field and a residue map to a finite
field of characteristic `p`. -/
def CanSpecialize (P : N.RigidForm k) (p : ℕ) : Prop :=
  ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (Q : N.RigidForm T)
    (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (_ : T →+* L),
    Q.map T.val.toRingHom = P

/-- The same model works outside the prime divisors of one nonzero integer. -/
theorem good_away_from [CharZero k] (P : N.RigidForm k) :
    ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (Q : N.RigidForm T),
      Q.map T.val.toRingHom = P ∧ ∃ m : ℤ, m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ m →
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p), Nonempty (T →+* L) := by
  obtain ⟨T,fg,Q,e⟩ := P.exists_finiteType_model
  exact ⟨T,fg,Q,e,finiteType_specialization T⟩

/-- Change coefficients to an algebraic closure of the residue field.
The result is an actual fusion category with unchanged fusion table. -/
theorem CanSpecialize.exists_fiber {P : N.RigidForm k} {p : ℕ} (h : P.CanSpecialize p) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p) (D : N.RigidForm K),
      Nonempty (FusionCategory K D.Space) ∧ ∀ {n : ℕ} (e : Fin n ≃ I),
        categoryTable k (P.data.numbering e) = categoryTable K (D.data.numbering e) := by
  obtain ⟨T,fg,Q,L,field,fin,ch,f,rfl⟩ := h
  let K := AlgebraicClosure L
  let g := (algebraMap L K).comp f
  exact ⟨K,inferInstance,inferInstance,inferInstance,Q.map g,⟨(Q.map g).fusion⟩,
    fun e => Q.fiber_table _ g e⟩

/-- Only finitely many primes fail to admit a common rigid presentation. -/
theorem finite_bad_primes [CharZero k] (P : N.RigidForm k) :
    {p : ℕ | p.Prime ∧ ¬ P.CanSpecialize p}.Finite := by
  obtain ⟨T,fg,Q,e,m,nz,h⟩ := P.good_away_from
  refine (Set.finite_Iic m.natAbs).subset ?_
  intro p hp
  by_contra outside
  have nd : ¬ (p : ℤ) ∣ m := by
    intro divides
    apply outside
    have dvd : p ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr divides
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd
  obtain ⟨L,field,fin,ch,⟨f⟩⟩ := h p hp.1 nd
  exact hp.2 ⟨T,fg,Q,L,field,fin,ch,f,e⟩

end FusionMultiplicity.Rules.RigidForm

universe z

/-- A presentation of a category by arbitrary finite multiplicity spaces,
including its linear monoidal comparison with the category of graded spaces. -/
structure RecouplingPresentation (k : Type z) [Field k] (C : Type*) [Category.{z} C]
    [FusionCategory k C] where
  I : Type z
  M : Type
  [labels : Fintype I]
  [slots : Fintype M]
  [decI : DecidableEq I]
  [decM : DecidableEq M]
  rules : Rules I M
  form : rules.RigidForm k
  equiv : form.Space ≌ C
  [linear : equiv.functor.Linear k]
  [monoidal : equiv.functor.Monoidal]


attribute [instance] RecouplingPresentation.labels RecouplingPresentation.slots
  RecouplingPresentation.decI RecouplingPresentation.decM

variable (k : Type) [Field k] (C : Type*) [Category.{0} C] [FusionCategory k C]

/-- A good prime in the recoupling model means there exists a gauge admitting
a common coefficient ring with a rigid specialization modulo `p`. -/
def HasRecouplingReduction (p : ℕ) : Prop :=
  ∃ P : RecouplingPresentation k C, P.form.CanSpecialize p

/-- A single presentation suffices for finiteness of the set of bad primes. -/
theorem finite_bad_recoupling_primes [CharZero k] (P : RecouplingPresentation k C) :
    {p : ℕ | p.Prime ∧ ¬ HasRecouplingReduction k C p}.Finite :=
  P.form.finite_bad_primes.subset fun _ hp => ⟨hp.1,fun h => hp.2 ⟨P,h⟩⟩

end CatLib
