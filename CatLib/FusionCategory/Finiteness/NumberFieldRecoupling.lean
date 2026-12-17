/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:05:44 +08:00
-/
module

public import CatLib.AlgebraicGeometry.OpenDescent
public import CatLib.FusionCategory.Finiteness.OpenGauge
public import CatLib.FusionCategory.Finiteness.Categorifications
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Number fields for fusion associators (EGNO 9.1.8)

Move the recoupling matrices, together with their inverses, inside the
open gauge orbit. The equations have integral coefficients. Thus we get
a number field inside the original field, an actual recoupling over it,
and a gauge equivalence after extension of scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

namespace FusionMultiplicity.Rules.Recoupling
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k]

/-- The ambient equations are preserved by any specialization of the
coordinates which preserves their polynomial relations over the prime field. -/
theorem recover_of_equations (A : N.Recoupling k) (K : Type) [Field K] [Algebra K k]
    (z : AssociatorCoordinate I M → k)
    (h : ∀ p : MvPolynomial (AssociatorCoordinate I M) K,
      MvPolynomial.aeval A.coordinates p = 0 → MvPolynomial.aeval z p = 0) :
    ∃ B : N.Recoupling k, B.coordinates = z := by
  have sol (e : AssociatorEquation I M) : N.associatorResidual z e = 0 := by
    simpa using h (N.associatorPolynomial K e) (by simp)
  exact ⟨N.recouplingOfSolution z sol, N.coordinates_recouplingOfSolution z sol⟩

variable [CharZero k] [IsAlgClosed k]

/-- An infinitesimally rigid solution of the pentagon has a gauge in which
both the associator and its inverse have coefficients in a number field. -/
theorem exists_numberField_gauge (A : N.Recoupling k) (h : A.InfinitesimallyRigid) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ B : N.Recoupling K,
      B.map (algebraMap K k) ∈ MulAction.orbit (N.VertexGauge k) A := by
  let c := recouplingChart N k
  have poly (a : N.AssociatorAlgebra k) :
      ∃ p : MvPolynomial (AssociatorCoordinate I M) k, ∀ y, c.point y a = MvPolynomial.eval y.coordinates p := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p, fun _ => rfl⟩
  obtain ⟨K,nf,B,mem,coeff⟩ := Affine.exists_numberField_coordinates c.point coordinates poly
    (N.isOpen_orbit_of_infinitesimallyRigid k A h) (MulAction.mem_orbit_self A)
    (A.recover_of_equations (algebraicClosure ℚ k))
  let R := K.toSubalgebra.restrictScalars ℤ
  let D := B.restrict R (fun a b c d x y => coeff (false,a,b,c,d,x,y))
    (fun a b c d x y => coeff (true,a,b,c,d,x,y))
  exact ⟨K,nf,D,mem⟩

end FusionMultiplicity.Rules.Recoupling

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]

/-- Number-field descent for a fusion category with a fixed marking of
its Grothendieck ring. The equivalence retains every simple label. -/
theorem Categorification.exists_numberField_recoupling
    {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ D : Q.rules.Recoupling K,
      ∃ E : (D.map (algebraMap K k)).Space ≌ C, E.functor.Linear k ∧
        Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (Q.indices i).rep) := by
  obtain ⟨K,nf,D,mem⟩ := Q.associator.exists_numberField_gauge Q.infinitesimallyRigid
  let A := D.map (algebraMap K k)
  obtain ⟨J,lin,⟨mon⟩,lines⟩ := A.equivalent_lines_of_mem_orbit (D := Q.associator)
    ((MulAction.orbitRel _ _).symm mem)
  exact ⟨K,nf,D,J.trans Q.associatorEquivalence,
    inferInstanceAs ((J.functor ⋙ Q.associatorEquivalence.functor).Linear k), ⟨inferInstance⟩,
    fun i => ⟨Q.associatorEquivalence.functor.mapIso (lines i).some ≪≫
      Q.associatorEquivalenceLineIso i⟩⟩

/-- Every fusion category admits a number-field recoupling whose base
change realizes the category by a linear tensor equivalence. -/
theorem FusionCategory.exists_numberField_recoupling (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type*) [Category.{0} C] [FusionCategory k C] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ (n m : ℕ) (N : Rules (Fin n) (Fin m))
      (D : N.Recoupling K) (E : (D.map (algebraMap K k)).Space ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let Q := categoryTableCategorification k (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨K,nf,D,E,lin,mon,_⟩ := Q.exists_numberField_recoupling
  exact ⟨K,nf,_,_,Q.rules,D,E,lin,mon⟩

end CatLib
