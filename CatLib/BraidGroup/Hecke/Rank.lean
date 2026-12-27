/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Hecke/Rank.
-/
module

public import CatLib.BraidGroup.Hecke.OcneanuTrace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# The Hecke algebra on `n` strands is free of rank `n!`

From the decomposition of `CatLib.BraidGroup.Hecke.Induced` (the algebra with `m + 1` generators is
`m + 2` copies of the algebra with `m` generators) it follows by induction that
`HeckeAlgebra R a b n` is a finitely generated free module over the ground ring, of rank `n!`.
-/

namespace CatLib.HeckeAlgebra

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- Families supported on the first `m + 2` indices are the same as functions on `Fin (m + 2)`. -/
def M0EquivPi (m : ℕ) :
    M0 (R := R) (a := a) (b := b) m ≃ₗ[R] (Fin (m + 2) → HeckeAlgebra R a b (m + 1)) where
  toFun v i := (v : ℕ → HeckeAlgebra R a b (m + 1)) i
  map_add' v w := rfl
  map_smul' r v := rfl
  invFun f := ⟨fun q => if h : q < m + 2 then f ⟨q, h⟩ else 0, fun q hq => by
    have : ¬ q < m + 2 := by omega
    simp [this]⟩
  left_inv v := by
    apply Subtype.ext
    funext q
    by_cases h : q < m + 2
    · simp [h]
    · simp only [h, dite_false]
      exact (v.2 q (by omega)).symm
  right_inv f := by
    funext i
    simp

/-- The Hecke algebra on at most one strand is the ground ring. -/
def equivOfLeOne {n : ℕ} (hn : n ≤ 1) : HeckeAlgebra R a b n ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (aug n hn).toLinearMap (Algebra.linearMap R (HeckeAlgebra R a b n))
    (by
      ext
      simp)
    (by
      ext x
      obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one hn x
      simp)

end Induced

private theorem finite_free (R : Type*) [CommRing R] (a b : R) (n : ℕ) :
    Module.Finite R (HeckeAlgebra R a b n) ∧ Module.Free R (HeckeAlgebra R a b n) := by
  induction n with
  | zero =>
    let e := (Induced.equivOfLeOne (R := R) (a := a) (b := b) (Nat.zero_le 1)).symm
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n ih =>
    cases n with
    | zero =>
      let e := (Induced.equivOfLeOne (R := R) (a := a) (b := b) (le_refl 1)).symm
      exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
    | succ m =>
      obtain ⟨hf, hg⟩ := ih
      let e := (Induced.M0EquivPi (R := R) (a := a) (b := b) m).symm.trans (Induced.equiv m)
      exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- The Hecke algebra is a free module over the ground ring. -/
theorem free (R : Type*) [CommRing R] (a b : R) (n : ℕ) :
    Module.Free R (HeckeAlgebra R a b n) := (finite_free R a b n).2

/-- The Hecke algebra is finitely generated over the ground ring. -/
theorem finite (R : Type*) [CommRing R] (a b : R) (n : ℕ) :
    Module.Finite R (HeckeAlgebra R a b n) := (finite_free R a b n).1

/-- **Basis theorem.**  Over a nontrivial commutative ring, the Hecke algebra on `n` strands has
rank `n!`. -/
theorem finrank_eq_factorial (R : Type*) [CommRing R] [Nontrivial R] (a b : R) (n : ℕ) :
    Module.finrank R (HeckeAlgebra R a b n) = n.factorial := by
  induction n with
  | zero =>
    rw [(Induced.equivOfLeOne (Nat.zero_le 1)).finrank_eq, Module.finrank_self, Nat.factorial_zero]
  | succ n ih =>
    cases n with
    | zero =>
      rw [(Induced.equivOfLeOne (le_refl 1)).finrank_eq, Module.finrank_self]
      rfl
    | succ m =>
      obtain ⟨hf, hg⟩ := finite_free R a b (m + 1)
      rw [← ((Induced.M0EquivPi m).symm.trans (Induced.equiv m)).finrank_eq, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih,
        Nat.factorial_succ (m + 1)]

end CatLib.HeckeAlgebra
