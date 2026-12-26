/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HopfAlgebra.QuantumTrace
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Bialgebra.GroupLike

@[expose] public section
/-! # Quantum traces at group-like elements of finite order -/

open Matrix
open scoped ComplexOrder

namespace Hopf

universe u v

/-- A group-like element of a finite-dimensional Hopf algebra over a field has finite order. -/
theorem exists_pow_eq_one_of_isGroupLikeElem {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] {g : A} (hg : IsGroupLikeElem k g) :
    ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hinj : Function.Injective fun n : ℕ => g ^ n := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge hle)).symm
    by_contra hne
    have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]
      exact hab.symm
    exact hcon (b - a) (by omega) ((hg.isUnit.pow a).mul_left_cancel h1)
  have hli : LinearIndependent k fun n : ℕ => g ^ n :=
    linearIndepOn_isGroupLikeElem.comp (fun n => ⟨g ^ n, hg.pow⟩)
      fun a b h => hinj (congrArg Subtype.val h)
  have := hli.finite
  exact not_finite ℕ

end Hopf
