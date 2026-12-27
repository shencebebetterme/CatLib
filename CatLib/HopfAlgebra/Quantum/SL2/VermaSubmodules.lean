/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BraidRep/GenericVerma/Submodules
and BraidRep/Homological/GenericVerma/Proofs.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Verma
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp

/-! # Reducibility of a quantum sl₂ Verma module

The basis consists of F-powers. A vanishing raising coefficient therefore yields
an invariant tail, and otherwise powers of E recover the highest vector. -/

@[expose] public section
noncomputable section

namespace CatLib.QuantumSL2.Verma

open Finsupp QuantumSL2Generator
variable {k : Type*} [Field k] {q s : kˣ}
local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)

/-- Generic parameters have distinct powers. -/
theorem pow_injective [CharZero k] (hind : AlgebraicIndependent ℚ ![Q,S]) :
    Function.Injective (fun i : ℕ => Q ^ i) := by
  intro i j e
  have he : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom k) ![Q,S]) :=
    hind.restrictScalars (R := ℤ) Rat.intCast_injective
  have he' : (MvPolynomial.X (0 : Fin 2) ^ i : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ j := he (by simpa using e)
  simpa only [MvPolynomial.totalDegree_X_pow] using congrArg MvPolynomial.totalDegree he'

theorem denominator_ne_of_injective (hp : Function.Injective (fun i : ℕ => Q ^ i)) : d ≠ 0 := by
  intro e
  have h : Q ^ 2 = Q ^ 0 := by rw [sq, pow_zero, ← mul_inv_cancel₀ q.ne_zero,
    ← sub_eq_zero.mp e]
  exact (by decide : (2 : ℕ) ≠ 0) (hp h)

theorem denominator_ne [CharZero k] (hind : AlgebraicIndependent ℚ ![Q,S]) : d ≠ 0 :=
  denominator_ne_of_injective (pow_injective hind)

/-- The coefficient of E at the next level vanishes precisely at a singular weight. -/
theorem raiseCoeff_eq_zero_iff (hp : Function.Injective (fun i : ℕ => Q ^ i)) (j : ℕ) :
    raiseCoeff q s (j+1) = 0 ↔ S ^ 2 = Q ^ (2*j) := by
  have hd := denominator_ne_of_injective hp
  have hI : quantumInteger k q (j+1 : ℕ) ≠ 0 := by
    rw [quantumInteger, zpow_neg, zpow_natCast]
    apply div_ne_zero _ hd
    intro h
    have he : Q ^ ((j+1) + (j+1)) = Q ^ 0 := by
      rw [pow_add, pow_zero, ← mul_inv_cancel₀ (pow_ne_zero (j+1) q.ne_zero)]
      exact congrArg (Q ^ (j+1) * ·) (sub_eq_zero.mp h)
    have := hp he
    omega
  rw [raiseCoeff, div_eq_zero_iff, or_iff_left hd, mul_eq_zero, or_iff_right hI, sub_eq_zero,
    Nat.add_sub_cancel, inv_pow, show 2*j = j+j by omega, pow_add, sq]
  field_simp

theorem E_apply (x : ℕ →₀ k) (i : ℕ) :
    rep q s (gen q E) x i = x (i+1) * raiseCoeff q s (i+1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, add_mul]
  | single j c =>
    rw [show single j c = c • v k j by simp [v], map_smul, rep_gen, generator_E]
    cases j with
    | zero => simp [v]
    | succ j =>
      by_cases h : j = i <;> simp [v, h]

theorem eq_bot_or_eq_top_of_invariant (hr : ∀ j, raiseCoeff q s (j+1) ≠ 0)
    {N : Submodule k (ℕ →₀ k)} (hN : ∀ u, ∀ x ∈ N, rep q s u x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  rcases eq_or_ne N ⊥ with h | h
  · exact Or.inl h
  have reduce : ∀ m : ℕ, ∀ x ∈ N, x m ≠ 0 → (∀ i, m < i → x i = 0) → v k 0 ∈ N := by
    intro m
    induction m with
    | zero =>
      intro x hx hn hbd
      refine (N.smul_mem_iff hn).mp ?_
      have he : x 0 • v k 0 = x := by
        ext i
        cases i with
        | zero => simp [v]
        | succ i => simp [v, hbd (i+1) (by omega)]
      exact he.symm ▸ hx
    | succ m ih =>
      intro x hx hn hbd
      refine ih _ (hN (gen q E) x hx) ?_ ?_
      · rw [E_apply]; exact mul_ne_zero hn (hr m)
      · intro i hi
        rw [E_apply, hbd _ (by omega), zero_mul]
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hne := Finsupp.support_nonempty_iff.mpr h0
  have hv := reduce _ x hx (Finsupp.mem_support_iff.mp (x.support.max'_mem hne))
    (fun i hi => by_contra fun e => (x.support.le_max' i (Finsupp.mem_support_iff.mpr e)).not_gt hi)
  right
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨u,rfl⟩ := cyclic q s y
  exact hN u _ hv

private theorem invariant_tail {j : ℕ} (h : raiseCoeff q s (j+1) = 0) (u : QuantumSL2 q) :
    ∀ x ∈ supported k k (Set.Ioi j), rep q s u x ∈ supported k k (Set.Ioi j) := by
  let N := supported k k (Set.Ioi j)
  have hu : u ∈ Algebra.adjoin k (Set.range (gen q)) := by rw [adjoin_range_gen]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    intro x hx
    rw [supported_eq_span_single] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m,hm,rfl⟩ := hx
      change rep q s _ (v k m) ∈ N
      have hvm : v k m ∈ N := single_mem_supported k _ hm
      change j < m at hm
      cases i with
      | K => rw [rep_gen, generator_K]; exact N.smul_mem _ hvm
      | Kinv => rw [rep_gen, generator_Kinv]; exact N.smul_mem _ hvm
      | F =>
        rw [rep_gen, generator_F]
        exact single_mem_supported k _ (show j < m+1 by omega)
      | E =>
        rw [rep_gen, generator_E]
        rcases (Nat.succ_le_of_lt hm).eq_or_lt with rfl | hlt
        · rw [h, zero_smul]; exact N.zero_mem
        · exact N.smul_mem _ (single_mem_supported k _ (show j < m-1 by omega))
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact N.smul_mem _ hx
  | algebraMap r =>
    intro x hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
    exact N.smul_mem _ hx
  | add u w _ _ hu hw =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem (hu x hx) (hw x hx)
  | mul u w _ _ hu hw =>
    intro x hx
    rw [map_mul, Module.End.mul_apply]
    exact hu _ (hw x hx)

/-- Reducibility criterion away from roots of unity. -/
theorem exists_invariant_iff (hp : Function.Injective (fun i : ℕ => Q ^ i)) :
    (∃ N : Submodule k (ℕ →₀ k), (∀ u, ∀ x ∈ N, rep q s u x ∈ N) ∧ N ≠ ⊥ ∧ N ≠ ⊤) ↔
      ∃ m : ℕ, S ^ 2 = Q ^ (2*m) := by
  constructor
  · rintro ⟨N,hN,hb,ht⟩
    by_contra h
    exact (eq_bot_or_eq_top_of_invariant (fun j hj => h ⟨j,
      (raiseCoeff_eq_zero_iff hp j).mp hj⟩) hN).elim hb ht
  · rintro ⟨m,hm⟩
    refine ⟨_, invariant_tail ((raiseCoeff_eq_zero_iff hp m).mpr hm), ?_, ?_⟩
    · intro e
      have h : v k (m+1) ∈ supported k k (Set.Ioi m) :=
        single_mem_supported k _ (show m < m+1 by omega)
      simp [e, v] at h
    · intro e
      have h : v k m ∈ supported k k (Set.Ioi m) := e ▸ Submodule.mem_top
      simpa [v] using (mem_supported' k _).mp h m (by simp)

/-- A generic Verma module has no proper nonzero invariant subspace. -/
theorem irreducible [CharZero k] (hind : AlgebraicIndependent ℚ ![Q,S])
    {N : Submodule k (ℕ →₀ k)} (hN : ∀ u, ∀ x ∈ N, rep q s u x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  by_contra! h
  obtain ⟨m, hm⟩ := (exists_invariant_iff (q := q) (s := s) (pow_injective hind)).mp
    ⟨N, hN, h⟩
  have he : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom k) ![Q,S]) :=
    hind.restrictScalars (R := ℤ) Rat.intCast_injective
  have e : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ (2*m) := he (by simpa using hm)
  have h' := congrArg (MvPolynomial.eval ![(1 : ℤ), 0]) e
  simp at h'

end CatLib.QuantumSL2.Verma
end
