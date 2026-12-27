/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:54:09 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.Tower
public import CatLib.GroupTheory.AdjacentPermutation
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # The symmetric group specialization of a Hecke algebra

The presentation by adjacent transpositions identifies the Hecke algebra
at parameters zero and one over any commutative ring with a group algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeckeAlgebra

open Equiv AdjacentRelations
open scoped MonoidAlgebra

variable {R : Type*} [CommRing R] {n : ℕ} (a b : R) (ha : a = 0) (hb : b = 1)

/-- The algebra map determined by adjacent transpositions. -/
def toPermAlgebra : HeckeAlgebra R a b n →ₐ[R] R[Perm (Fin n)] :=
  lift a b (fun i => MonoidAlgebra.of R _ (transposition n i))
    (fun i => by
      rw [← map_mul, (transposition_relations n).square i (by omega), ha, hb,
        zero_smul, zero_add, map_one, map_one])
    (fun i j h => by
      simp only [← map_mul, h]
      exact congrArg _ ((transposition_relations n).braid i (by omega)))
    (fun i j h => by
      simp only [← map_mul, (transposition_relations n).distant i j h (by omega)])

theorem toPermAlgebra_T (i : Fin (n - 1)) :
    toPermAlgebra a b ha hb (T a b i) = MonoidAlgebra.of R _ (transposition n i) :=
  lift_T a b _ _ _ _ i

theorem toPermAlgebra_bijective : Function.Bijective (toPermAlgebra (n := n) a b ha hb) := by
  constructor
  · let t : ℕ → HeckeAlgebra R a b n :=
      fun i => if h : i < n - 1 then T a b ⟨i,h⟩ else 1
    have ht : AdjacentRelations n t := by
      constructor
      · intro i h
        simp only [t, dite_eq_left (show i < n - 1 by omega), T_mul_self]
        rw [ha, hb, zero_smul, zero_add, map_one]
      · intro i h
        simp only [t, dite_eq_left (show i < n - 1 by omega), dite_eq_left (show i+1 < n - 1 by omega)]
        exact T_braid _ _ _ _ rfl
      · intro i j h h'
        simp only [t, dite_eq_left (show i < n - 1 by omega), dite_eq_left (show j < n - 1 by omega)]
        exact T_comm _ _ _ _ h
    obtain ⟨f, hf⟩ := exists_extension ht
    let g := MonoidAlgebra.lift R _ _ f
    have h : g.comp (toPermAlgebra (n := n) a b ha hb) = AlgHom.id _ _ := by
      apply algHom_ext
      intro i
      rw [AlgHom.comp_apply, toPermAlgebra_T, MonoidAlgebra.lift_of, hf i (by omega)]
      simp [t, i.isLt]
    exact Function.LeftInverse.injective (g := g) fun x => DFunLike.congr_fun h x
  · have hof (σ : Perm (Fin n)) : MonoidAlgebra.of R _ σ ∈
        (toPermAlgebra (n := n) a b ha hb).range := by
      have hm : σ ∈ generated n (transposition n) := by rw [generated_transposition]; trivial
      induction hm using Submonoid.closure_induction with
      | mem σ h =>
        obtain ⟨i, hi, rfl⟩ := h
        exact ⟨T a b ⟨i, by omega⟩, toPermAlgebra_T a b ha hb _⟩
      | one => rw [map_one]; exact one_mem _
      | mul σ τ _ _ hσ hτ => rw [map_mul]; exact mul_mem hσ hτ
    intro x
    show x ∈ (toPermAlgebra (n := n) a b ha hb).range
    induction x using MonoidAlgebra.induction_on with
    | of σ => exact hof σ
    | add y z hy hz => exact add_mem hy hz
    | smul r y hy => exact Subalgebra.smul_mem _ hy r

/-- The Hecke algebra at parameters zero and one is the symmetric group algebra. -/
def permAlgEquiv : HeckeAlgebra R a b n ≃ₐ[R] R[Perm (Fin n)] :=
  AlgEquiv.ofBijective (toPermAlgebra a b ha hb) (toPermAlgebra_bijective a b ha hb)

end CatLib.HeckeAlgebra
