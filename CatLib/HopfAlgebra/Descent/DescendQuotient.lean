/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:34:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.MatrixQuotients
public import CatLib.HopfAlgebra.Descent.SemisimpleModel

/-! # Restricting a full matrix quotient to a ring of definition -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

variable {R k A H ι : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra R k]
    [IsTorsionFree R k] {n : ℕ}
    [Ring A] [Algebra R A] [Ring H]

theorem quotient_of_restriction (q : A →ₐ[R] Matrix (Fin n) (Fin n) k)
    (mem : ∀ a i j, q a i j ∈ Set.range (algebraMap R k))
    (units : ∀ i j, ∃ a : A, q a = Matrix.single i j 1) :
    MatrixQuotient R A n := by
  let φ : Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) k :=
    (Algebra.ofId R k).mapMatrix
  have inj : Injective φ := fun _ _ h => Matrix.ext fun i j =>
    (FaithfulSMul.algebraMap_injective R k) (congrFun (congrFun h i) j)
  let e := AlgEquiv.ofInjective φ inj
  have le (a : A) : q a ∈ φ.range := by
    choose M h using mem a
    exact ⟨Matrix.of M,Matrix.ext h⟩
  let f := e.symm.toAlgHom.comp (q.codRestrict φ.range le)
  refine ⟨f,quotient_of_units f ?_⟩
  intro i j
  obtain ⟨a,t⟩ := units i j
  refine ⟨a,?_⟩
  apply e.symm_apply_eq.mpr
  apply Subtype.ext
  change q a = φ (Matrix.single i j 1)
  simp only [φ,t,AlgHom.mapMatrix_apply,Matrix.map_single,map_one]

section
variable [Algebra k H] [Algebra R H] [IsScalarTower R k H] {b : Basis ι k H}

/-- It suffices to store the images of basis vectors and the preimages
of the matrix units. No minor or determinant needs to be chosen. -/
theorem quotient_of_span (U : Subalgebra R H)
    (e : ∀ a, a ∈ U ↔ a ∈ Submodule.span R (Set.range b))
    (q : H →ₐ[k] Matrix (Fin n) (Fin n) k)
    (mem : ∀ l i j, q (b l) i j ∈ Set.range (algebraMap R k))
    (units : ∀ i j, ∃ a ∈ Submodule.span R (Set.range b), q a = Matrix.single i j 1) :
    MatrixQuotient R U n := by
  let T := (q.restrictScalars R).comp U.val
  apply quotient_of_restriction T
  · rintro ⟨a,w⟩ i j
    change q a i j ∈ Set.range (algebraMap R k)
    replace w := (e a).mp w
    induction w using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l,e⟩ := h
      rw [← e]
      exact mem l i j
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ h p =>
      obtain ⟨u,t⟩ := h
      obtain ⟨v,s⟩ := p
      exact ⟨u+v,by rw [map_add,map_add,Matrix.add_apply,t,s]⟩
    | smul c x _ h =>
      obtain ⟨u,t⟩ := h
      refine ⟨c*u,?_⟩
      rw [map_mul,t,← algebraMap_smul k c x,map_smul,Matrix.smul_apply,smul_eq_mul]
  intro i j
  obtain ⟨a,t,y⟩ := units i j
  exact ⟨⟨a,(e a).mpr t⟩,y⟩

end

variable [HopfAlgebra k H] [Algebra R H] [IsScalarTower R k H] {b : Basis ι k H}

theorem DefinedOver.quotient (d : DefinedOver R b)
    (q : H →ₐ[k] Matrix (Fin n) (Fin n) k)
    (mem : ∀ l i j, q (b l) i j ∈ Set.range (algebraMap R k))
    (units : ∀ i j, ∃ a ∈ Submodule.span R (Set.range b), q a = Matrix.single i j 1) :
    MatrixQuotient R d.algebra n :=
  quotient_of_span d.algebra (fun _ => Iff.rfl) q mem units

end CatLib.ScalarDescent
