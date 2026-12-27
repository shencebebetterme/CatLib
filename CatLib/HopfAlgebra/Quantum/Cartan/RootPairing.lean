/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:41:35 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Positivity
public import CatLib.LieTheory.RootSystem.ConnectedDiagram

/-!
# Cartan data from crystallographic root systems

For quantum groups the first matrix index labels a coroot. Mathlib labels
a root first, so passage to a simple system transposes the matrix.
-/

@[expose] public section

namespace CatLib.QuantumGroup.CartanDatum

open Matrix

variable {ι : Type*}

/-- A finite Cartan matrix admits a positive integral symmetrizer. -/
theorem exists_of_isFiniteCartan [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    (h : A.IsFiniteCartan) : ∃ C : CartanDatum ι, C.A = A ∧ C.IsFiniteType := by
  obtain ⟨d, hd, hp⟩ := h.exists_posDef
  have hnat (i : ι) : (Int.toNat (d i) : ℤ) = d i := Int.toNat_of_nonneg (hd i).le
  have symm (i j : ι) : (Int.toNat (d i) : ℤ) * A i j = (Int.toNat (d j) : ℤ) * A j i := by
    simpa [Matrix.conjTranspose_apply, diagonal_mul, hnat] using
      congrFun (congrFun hp.isHermitian j) i
  let C : CartanDatum ι := ⟨A, h.diag, h.offDiag_nonpos, fun i => (d i).toNat,
    fun i => by have := hd i; omega, symm⟩
  refine ⟨C, rfl, isFiniteType_iff_posDef.mpr ?_⟩
  have he : Matrix.of C.pairing = diagonal d * A := by
    ext i j
    simp [C, pairing, hnat, diagonal_mul]
  exact he.symm ▸ hp

/-- The absence of a nontrivial block decomposition means connectedness. -/
theorem isIndecomposable_iff_connected [Fintype ι] (C : CartanDatum ι) :
    C.IsIndecomposable ↔ Nonempty ι ∧
      ∀ i j, Relation.ReflTransGen (fun a b => C.A a b ≠ 0) i j := by
  classical
  refine and_congr_right fun _ => ⟨fun h i j => ?_, fun h S hS he => ?_⟩
  · let R := Relation.ReflTransGen (fun a b => C.A a b ≠ 0)
    let S := Finset.univ.filter (R i)
    have mem (a : ι) : a ∈ S ↔ R i a := by simp [S]
    have hu : S = Finset.univ := h S ⟨i, (mem i).mpr .refl⟩ fun a ha b hb =>
      by_contra fun e => hb ((mem b).mpr (((mem a).mp ha).tail e))
    exact (mem j).mp (hu.symm ▸ Finset.mem_univ j)
  · obtain ⟨i, hi⟩ := hS
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    induction h i j with
    | refl => exact hi
    | tail _ e ih => exact by_contra fun hj => e (he _ ih _ hj)

/-- A based root system gives finite Cartan data. In positive rank its irreducibility
is equivalent to indecomposability of those data. -/
theorem exists_of_base {K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι]
    (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [Nontrivial M] (b : P.Base) :
    ∃ C : CartanDatum b.support, C.A = b.cartanMatrixᵀ ∧ C.IsFiniteType ∧
      (C.IsIndecomposable ↔ P.IsIrreducible) := by
  classical
  obtain ⟨C, hA, ht⟩ := exists_of_isFiniteCartan b.cartanMatrix_isFiniteCartan.transpose
  refine ⟨C, hA, ht, ?_⟩
  rw [C.isIndecomposable_iff_connected, LieTheory.irreducible_iff_dynkin_connected P b,
    and_iff_right b.support_nonempty.to_subtype, hA]
  rfl

end CatLib.QuantumGroup.CartanDatum
