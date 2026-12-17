/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:54:44 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.MinimalRow
public import CatLib.RepresentationTheory.PartitionDiagram.RetractPairing
public import CatLib.RepresentationTheory.PartitionDiagram.ColorNaturality
public import CatLib.RepresentationTheory.SpechtColors

/-! # The polynomial dimension of a constant Young projector

The same linear combination of permutation diagrams works at every
parameter. Closing each equality pattern gives a falling factorial.
At an integer the result is the dimension of the usual Schur summand
of the whole permutation tensor power, before removing shorter rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Polynomial
open scoped MonoidAlgebra Classical Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
variable {k : Type} [Field k] {r : ℕ}

/-- A diagram independent of the parameter. -/
def constantDiagram (k : Type) [Field k] (r : ℕ) :
    k[Equiv.Perm (Fin r)] →ₗ[k] Diagrams k (Fin r) (Fin r) :=
  End.linearEquiv.toLinearMap ∘ₗ (permutationAction (standard (0:k) r)).toLinearMap

theorem constantDiagram_of (σ : Equiv.Perm (Fin r)) :
    constantDiagram k r (MonoidAlgebra.of k _ σ) = Finsupp.single (graph σ) 1 := by
  change ((permutationAction (standard (0:k) r)) _).asHom = _
  erw [permutationAction,MonoidAlgebra.lift_of]
  rfl

theorem rowTrace_permMap (t : k) (a : k[Equiv.Perm (Fin r)]) :
    rowTrace (standard t r) (permMap (standard t r) a) = close t (constantDiagram k r a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single σ c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,map_smul,map_smul,
      map_smul,map_smul,constantDiagram_of]
    erw [permMap_of,trace_map]
    rfl

local instance (priority := high + 1) (r : ℕ) : DecidableEq (Fin r) :=
  fun _ _ => Classical.propDecidable _

theorem evaluate_constant (n : ℕ) (a : k[Equiv.Perm (Fin r)]) :
    (evaluate k n (constantDiagram k r a)).vecMulLinear = Specht.places k n r a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,map_add,← ha,← hb]
    exact LinearMap.ext fun v => Matrix.vecMul_add _ _ _
  | single σ c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,map_smul,map_smul,
      map_smul,constantDiagram_of]
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply]
    change v ᵥ* (c • _) = _
    rw [Matrix.vecMul_smul]
    congr 1
    funext y
    exact (relabel_apply k n (A := standard (n:k) r) (B := standard (n:k) r) σ v y).trans
      (Specht.places_apply σ v y).symm

theorem close_trace (n : ℕ) {A : Type} [Fintype A] (f : Diagrams k A A) :
    close (n:k) f = LinearMap.trace k _ (evaluate k n f).vecMulLinear := by
  rw [close_nat,← Matrix.mulVecLin_transpose]
  change _ = LinearMap.trace k _ (evaluate k n f)ᵀ.toLin'
  rw [Matrix.trace_toLin'_eq,Matrix.trace_transpose]

def closurePolynomial {A : Type} [Fintype A] (f : Diagrams k A A) : Polynomial k :=
  letI := Fintype.ofFinite (Setoid A)
  ∑ P : Setoid A, Polynomial.C (pattern k _ f (P.comap (Sum.elim id id))) * weight k P

theorem closurePolynomial_eval {A : Type} [Fintype A] (f : Diagrams k A A) (t : k) :
    (closurePolynomial f).eval t = close t f := by
  rw [close_apply,closurePolynomial,eval_finsetSum]
  simp only [eval_mul,eval_C]

variable [CharZero k]

def schurPolynomial (k : Type) [Field k] [CharZero k] (q : Nat.Partition r) : Polynomial k :=
  closurePolynomial (constantDiagram k r (Specht.projector k q))

theorem rowTrace_projector (t : k) (q : Nat.Partition r) :
    rowTrace (standard t r) (permMap (standard t r) (Specht.projector k q)) =
      (schurPolynomial k q).eval t := by
  rw [schurPolynomial,closurePolynomial_eval,rowTrace_permMap]

variable (k) in
theorem schurPolynomial_nat (n : ℕ) (q : Nat.Partition r) :
    (schurPolynomial k q).eval (n:k) =
      (Module.finrank k (LinearMap.range (Specht.places k n r (Specht.projector k q))) : k) := by
  rw [schurPolynomial,closurePolynomial_eval,close_trace,evaluate_constant]
  have h : IsIdempotentElem (Specht.places k n r (Specht.projector k q)) :=
    by rw [IsIdempotentElem,← map_mul,Specht.projector_idem]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace

end CatLib.PartitionDiagram
