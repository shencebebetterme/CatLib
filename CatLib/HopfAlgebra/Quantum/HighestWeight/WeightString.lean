/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Basic

@[expose] public section
namespace CatLib

section

/-
Strings of a raising and a lowering operator: injectivity of powers of the lowering operator.
-/

/-!
# Weight strings in rank one

Let `E`, `F` be linear operators on a vector space `V` and `W m`, `m : ℤ`, subspaces with
`E (W m) ⊆ W (m + 2)`, `F (W m) ⊆ W (m - 2)` and `E F - F E = c m` on `W m`, for scalars `c m`.
This is the situation of a module over quantum `𝔰𝔩₂`, with `W m` the space where `K` acts by
`v ^ m` and `c m` the quantum integer `[m]`.

Assume that the partial sums `c M + c (M - 2) + ⋯ + c (M - 2 b)` do not vanish for natural
numbers `b < M` (they are `[b + 1] [M - b]`).  Then on a vector of weight `m ≥ 0` that is
killed by a power of `E`, the operator `F ^ m` is injective (`pow_apply_eq_zero_imp`).

The auxiliary statements are the commutation rules of `E` with powers of `F` on vectors killed
by `E` (`E_F_pow_succ_apply`, `E_pow_F_pow_apply`), of powers of `E` with `F`
(`E_pow_succ_F_apply`), and the vanishing of `E ^ a (F ^ b x)` when `a` exceeds `b` by the
nilpotency order of `E` on `x` (`E_pow_F_pow_apply_eq_zero`).
-/

namespace QuantumGroup.WeightString

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {E F : Module.End k V} {W : ℤ → Submodule k V} {c : ℤ → k}

section

variable (hE : ∀ m x, x ∈ W m → E x ∈ W (m + 2)) (hF : ∀ m x, x ∈ W m → F x ∈ W (m - 2))
  (hEF : ∀ m x, x ∈ W m → E (F x) - F (E x) = c m • x)

include hF in
/-- Powers of `F` lower the weight. -/
theorem F_pow_mem {m : ℤ} {x : V} (hx : x ∈ W m) (b : ℕ) : (F ^ b) x ∈ W (m - 2 * b) := by
  induction b with
  | zero => simpa using hx
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := hF _ _ ih
    have e : m - 2 * (b : ℤ) - 2 = m - 2 * ((b + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at this

include hE in
/-- Powers of `E` raise the weight. -/
theorem E_pow_mem {m : ℤ} {x : V} (hx : x ∈ W m) (a : ℕ) : (E ^ a) x ∈ W (m + 2 * a) := by
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := hE _ _ ih
    have e : m + 2 * (a : ℤ) + 2 = m + 2 * ((a + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at this

include hF hEF in
/-- On a vector `y` of weight `M` killed by `E`: `E (F ^ (b + 1) y)` is a multiple of
`F ^ b y`. -/
theorem E_F_pow_succ_apply {M : ℤ} {y : V} (hy : y ∈ W M) (hEy : E y = 0) (b : ℕ) :
    E ((F ^ (b + 1)) y) = (∑ s ∈ Finset.range (b + 1), c (M - 2 * s)) • (F ^ b) y := by
  induction b with
  | zero =>
    have h := hEF M y hy
    rw [hEy, map_zero, sub_zero] at h
    simpa using h
  | succ b ih =>
    have hmem := F_pow_mem hF hy (b + 1)
    have h := hEF _ _ hmem
    rw [pow_succ' F (b + 1), Module.End.mul_apply, sub_eq_iff_eq_add.mp h, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul, Finset.sum_range_succ _ (b + 1)]
    push_cast
    ring_nf

include hF hEF in
/-- On a vector `y` of weight `M` killed by `E`: `E ^ b (F ^ b y)` is a multiple of `y`. -/
theorem E_pow_F_pow_apply {M : ℤ} {y : V} (hy : y ∈ W M) (hEy : E y = 0) (b : ℕ) :
    (E ^ b) ((F ^ b) y)
      = (∏ t ∈ Finset.range b, ∑ s ∈ Finset.range (t + 1), c (M - 2 * s)) • y := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ E b, Module.End.mul_apply, E_F_pow_succ_apply hF hEF hy hEy, map_smul, ih,
      smul_smul, Finset.prod_range_succ, mul_comm]

include hE hEF in
/-- The commutation of a power of `E` with `F` on a weight vector. -/
theorem E_pow_succ_F_apply (N : ℕ) {m : ℤ} {x : V} (hx : x ∈ W m) :
    (E ^ (N + 1)) (F x)
      = F ((E ^ (N + 1)) x) + (∑ s ∈ Finset.range (N + 1), c (m + 2 * s)) • (E ^ N) x := by
  induction N generalizing m x with
  | zero =>
    have h := hEF m x hx
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Finset.range_one,
      Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero]
    rw [← h]
    abel
  | succ N ih =>
    have h := hEF m x hx
    have h2 := ih (hE m x hx)
    have e1 : (E ^ (N + 1)) (E x) = (E ^ (N + 1 + 1)) x := by
      rw [pow_succ E (N + 1), Module.End.mul_apply]
    have e2 : (E ^ N) (E x) = (E ^ (N + 1)) x := by
      rw [pow_succ E N, Module.End.mul_apply]
    have e3 : ∑ s ∈ Finset.range (N + 1 + 1), c (m + 2 * s)
        = ∑ s ∈ Finset.range (N + 1), c (m + 2 + 2 * s) + c m := by
      rw [Finset.sum_range_succ' _ (N + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        push_cast
        ring
      · simp
    have step : (E ^ (N + 1 + 1)) (F x)
        = c m • (E ^ (N + 1)) x + (E ^ (N + 1)) (F (E x)) := by
      rw [pow_succ E (N + 1), Module.End.mul_apply, sub_eq_iff_eq_add.mp h, map_add, map_smul]
    rw [step, h2, e1, e2, e3, add_smul]
    abel

include hE hF hEF in
/-- If `E ^ N` kills the weight vector `x`, then `E ^ a` kills `F ^ b x` for `a ≥ b + N`. -/
theorem E_pow_F_pow_apply_eq_zero (b : ℕ) {N : ℕ} {m : ℤ} {x : V} (hx : x ∈ W m)
    (hN : (E ^ N) x = 0) {a : ℕ} (ha : b + N ≤ a) : (E ^ a) ((F ^ b) x) = 0 := by
  induction b generalizing N m x a with
  | zero =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_zero, Module.End.one_apply, zero_add, add_comm, pow_add, Module.End.mul_apply, hN,
      map_zero]
  | succ b ih =>
    have h1 : (E ^ (N + 1)) (F x) = 0 := by
      rw [E_pow_succ_F_apply hE hEF N hx, pow_succ' E N, Module.End.mul_apply, hN, map_zero,
        map_zero, smul_zero, add_zero]
    rw [pow_succ F b, Module.End.mul_apply]
    exact ih (hF m x hx) h1 (by omega)

include hE hF hEF in
/-- **Injectivity of `F ^ m` on weight `m ≥ 0`**: a vector of weight `m` that is killed by a
power of `E` and by `F ^ m` is zero, provided the partial sums of the `c`s do not vanish. -/
theorem pow_apply_eq_zero_imp
    (hc : ∀ M b : ℕ, b < M → ∑ s ∈ Finset.range (b + 1), c ((M : ℤ) - 2 * s) ≠ 0)
    (N : ℕ) {m : ℕ} {x : V} (hx : x ∈ W m) (hN : (E ^ N) x = 0) (hFx : (F ^ m) x = 0) :
    x = 0 := by
  induction N generalizing x with
  | zero => simpa using hN
  | succ N ih =>
    refine ih hx ?_ hFx
    set z := (E ^ N) x with hz
    have hzW : z ∈ W ((m + 2 * N : ℕ) : ℤ) := by
      have := E_pow_mem hE hx N
      have e : (m : ℤ) + 2 * (N : ℤ) = ((m + 2 * N : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
    have hEz : E z = 0 := by
      rw [hz, ← Module.End.mul_apply, ← pow_succ']
      exact hN
    set p := ∏ t ∈ Finset.range N, ∑ s ∈ Finset.range (t + 1), c (((m + 2 * N : ℕ) : ℤ) - 2 * s)
      with hp
    have hp0 : p ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun t ht => hc _ t ?_
      have := Finset.mem_range.mp ht
      omega
    set p' := ∏ t ∈ Finset.range (m + N),
      ∑ s ∈ Finset.range (t + 1), c (((m + 2 * N : ℕ) : ℤ) - 2 * s) with hp'
    have hp'0 : p' ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun t ht => hc _ t ?_
      have := Finset.mem_range.mp ht
      omega
    set y := p⁻¹ • z with hy
    have hyW : y ∈ W ((m + 2 * N : ℕ) : ℤ) := Submodule.smul_mem _ _ hzW
    have hEy : E y = 0 := by rw [hy, map_smul, hEz, smul_zero]
    set x' := x - (F ^ N) y with hx'
    have hx'W : x' ∈ W m := by
      refine Submodule.sub_mem _ hx ?_
      have := F_pow_mem hF hyW N
      have e : ((m + 2 * N : ℕ) : ℤ) - 2 * (N : ℤ) = (m : ℤ) := by push_cast; ring
      rwa [e] at this
    have hNx' : (E ^ N) x' = 0 := by
      rw [hx', map_sub, E_pow_F_pow_apply hF hEF hyW hEy, ← hp, hy, smul_smul,
        mul_inv_cancel₀ hp0, one_smul, sub_self]
    have h1 : (E ^ (m + N)) ((F ^ m) x') = 0 :=
      E_pow_F_pow_apply_eq_zero hE hF hEF m hx'W hNx' le_rfl
    have h2 : (E ^ (m + N)) ((F ^ m) x) = 0 := by rw [hFx, map_zero]
    have h3 : (E ^ (m + N)) ((F ^ (m + N)) y) = 0 := by
      have e : x = x' + (F ^ N) y := by rw [hx']; abel
      have e4 : (F ^ m) ((F ^ N) y) = (F ^ (m + N)) y := by
        rw [pow_add, Module.End.mul_apply]
      rw [e, map_add, map_add, h1, zero_add, e4] at h2
      exact h2
    rw [E_pow_F_pow_apply hF hEF hyW hEy, ← hp'] at h3
    have hy0 : y = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact absurd h hp'0
      · exact h
    rw [hy] at hy0
    rcases smul_eq_zero.mp hy0 with h | h
    · exact absurd h (inv_ne_zero hp0)
    · exact h

end

end QuantumGroup.WeightString

end
