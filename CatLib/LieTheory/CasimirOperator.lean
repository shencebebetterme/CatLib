/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:38:03 +08:00
-/
module

public import CatLib.LieTheory.TraceKernel
public import CatLib.LieTheory.EnvelopingAlgebra.Casimir

/-! # The Casimir operator for the trace form

For a nontrivial action of a semisimple Lie algebra the Casimir of the
trace complement is equivariant, vanishes on trivial quotients and has
nonzero trace. The construction works over any characteristic-zero field.
-/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k L M : Type*) [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- Act on a representation by the Casimir of its own trace form. -/
noncomputable def traceCasimir (h : (traceForm k L M).Nondegenerate) : End k M :=
  UniversalEnvelopingAlgebra.lift k (toEnd k L M)
    (casimirOfBasis _ h (finBasis k L))

/-- Centrality of the Casimir implies equivariance. -/
theorem traceCasimir_commute (h : (traceForm k L M).Nondegenerate) (x : L) :
    Commute (toEnd k L M x) (traceCasimir k L M h) := by
  have hc := casimirOfBasis_mem_center _ h (traceForm_lieInvariant k L M) (finBasis k L)
  have e := congrArg (UniversalEnvelopingAlgebra.lift k (toEnd k L M))
    (Subring.mem_center_iff.mp hc (UniversalEnvelopingAlgebra.ι k x))
  rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at e
  exact e

theorem traceCasimir_eq_sum (h : (traceForm k L M).Nondegenerate) :
    traceCasimir k L M h = ∑ i, toEnd k L M (finBasis k L i) *
      toEnd k L M ((traceForm k L M).dualBasis h (finBasis k L) i) := by
  simp [traceCasimir,casimirOfBasis]

/-- Each pair of dual basis elements contributes one to the trace. -/
theorem trace_traceCasimir (h : (traceForm k L M).Nondegenerate) :
    LinearMap.trace k M (traceCasimir k L M h) = (finrank k L : k) := by
  rw [traceCasimir_eq_sum, map_sum]
  let b := finBasis k L
  let d := (traceForm k L M).dualBasis h b
  have term (i : Fin (finrank k L)) :
      LinearMap.trace k M (toEnd k L M (b i) * toEnd k L M (d i)) = 1 := by
    change traceForm k L M (b i) (d i) = 1
    rw [traceForm_comm, ← LinearMap.BilinForm.dualBasis_repr_apply h]
    simp [d]
  simpa using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => term i)

/-- A linear map vanishing on the action also annihilates the Casimir operator. -/
theorem traceCasimir_killed (h : (traceForm k L M).Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module k W] (f : M →ₗ[k] W)
    (hf : ∀ x : L, ∀ m : M, f ⁅x,m⁆ = 0) (m : M) : f (traceCasimir k L M h m) = 0 := by
  rw [traceCasimir_eq_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun _ _ => hf _ _

variable [FiniteDimensional k M] [CharZero k] [IsSemisimple k L]

/-- If the action is nontrivial, there is an equivariant endomorphism with
nonzero trace whose image lies in the kernel of any trivial quotient. -/
theorem exists_equivariant_of_nontrivial_action (h : ¬ ∀ x : L, ∀ m : M, ⁅x,m⁆ = 0)
    {W : Type*} [AddCommGroup W] [Module k W] (f : M →ₗ[k] W)
    (hf : ∀ x : L, ∀ m : M, f ⁅x,m⁆ = 0) :
    ∃ C : End k M, (∀ x : L, Commute (toEnd k L M x) C) ∧
      (∀ m : M, f (C m) = 0) ∧ ¬ _root_.IsNilpotent C := by
  obtain ⟨I,hi,cover⟩ := exists_trace_complement k L M
  have : Nontrivial I := by
    by_contra! sub
    apply h
    intro x m
    obtain ⟨y,hy⟩ := cover x
    rw [hy,Subsingleton.elim y 0,zero_lie]
  refine ⟨traceCasimir k I M hi,?_,traceCasimir_killed k I M hi f (fun x => hf (x : L)),?_⟩
  · intro x
    obtain ⟨y,hy⟩ := cover x
    rw [show toEnd k L M x = toEnd k I M y from LinearMap.ext hy]
    exact traceCasimir_commute k I M hi y
  · intro hn
    have hz := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
    rw [trace_traceCasimir] at hz
    exact (Nat.cast_ne_zero.mpr (finrank_pos (R := k) (M := I)).ne') hz

end CatLib.LieTheory
