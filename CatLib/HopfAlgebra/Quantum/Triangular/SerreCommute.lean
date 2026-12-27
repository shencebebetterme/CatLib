/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Serre
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

@[expose] public section
namespace CatLib

/-!
# Commutators of iterated twisted commutators with lowering elements

Let `S m = bracketList x (geometricTwists r p m) z` be the iterated twisted commutator of `x` on `z` with
twists `r, r p, …, r p^(m-1)` (so `S (m + 1) = x * S m - (r * p ^ m) • (S m * x)`).  The quantum
Serre element is the case `p = v ^ 2`, `r = v ^ (1 - n)`, `m = n`.

Main results:

* `bracketList_geometric_mul_same`: the commutator of `S (m + 1)` with an element `f` such that
  `x * f = f * x + c • (K - Kinv)` and `z * f = f * z`;
* `bracketList_geometric_mul_other`: the commutator of `S m` with an element `f` such that
  `x * f = f * x` and `z * f = f * z + c • (K - Kinv)`;
* `bracketList_geometric_mul_same_comm`, `bracketList_geometric_mul_other_comm`: criteria for `S n` to
  commute with `f`.  They give that quantum Serre elements in the raising generators commute
  with all lowering generators in any algebra satisfying the other relations.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- Iterate the braided commutator with a list of arbitrary scalar twists.
The rightmost twist acts first. -/
def bracketList (x : A) (ts : List k) (z : A) : A :=
  ts.foldr (fun t y => bracket t x y) z

@[simp] theorem bracketList_nil (x z : A) : bracketList x ([] : List k) z = z := rfl

@[simp] theorem bracketList_cons (x z : A) (t : k) (ts : List k) :
    bracketList x (t :: ts) z = x * bracketList x ts z - t • (bracketList x ts z * x) := rfl

/-- Algebra homomorphisms commute with iterated twisted commutators. -/
lemma map_bracketList {B' : Type*} [Ring B'] [Algebra k B'] (f : A →ₐ[k] B') (x z : A) (ts : List k) :
    f (bracketList x ts z) = bracketList (f x) ts (f z) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [bracketList_cons, map_sub, map_mul, map_smul, ih]

/-- The twists of the quantum Serre relation: `c * p ^ (m - 1)`, …, `c * p`, `c`, in a
monoid. -/
def geometricTwists {M : Type*} [Monoid M] (c p : M) : ℕ → List M
  | 0 => []
  | m + 1 => (c * p ^ m) :: geometricTwists c p m

@[simp] lemma geometricTwists_zero {M : Type*} [Monoid M] (c p : M) : geometricTwists c p 0 = [] := rfl

@[simp] lemma geometricTwists_succ {M : Type*} [Monoid M] (c p : M) (m : ℕ) :
    geometricTwists c p (m + 1) = (c * p ^ m) :: geometricTwists c p m := rfl

/-- With the geometric twists of a root string the list action recovers
the native Drinfeld–Jimbo adjoint operator. -/
theorem bracketList_eq_adString (q : kˣ) (a : ℤ) (x z : A) (n : ℕ) :
    bracketList x (geometricTwists (weight q a) (weight q 2) n) z = adString q a x z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : weight q 2 ^ n = weight q (2 * n) := by
      rw [weight, weight, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [geometricTwists_succ, bracketList_cons, ih, hw, ← weight_add, adString_succ, bracket]

/-- There are `m` twists in `geometricTwists c p m`. -/
theorem length_geometricTwists (c p : k) (m : ℕ) : (geometricTwists c p m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Rescaling the two arguments rescales the iterated twisted commutator. -/
theorem bracketList_smul_smul (a b : k) (x z : A) (ts : List k) :
    bracketList (a • x) ts (b • z) = (a ^ ts.length * b) • bracketList x ts z := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [bracketList_cons, bracketList_cons, ih]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, List.length_cons]
    congr 1
    · congr 1; ring
    · congr 1; ring

/-- An element commuting with `x` and `z` commutes with their iterated twisted commutators. -/
theorem bracketList_mul_comm {x z f : A} (hx : x * f = f * x) (hz : z * f = f * z) (ts : List k) :
    bracketList x ts z * f = f * bracketList x ts z := by
  induction ts with
  | nil => simpa using hz
  | cons t ts ih =>
    have h1 : x * bracketList x ts z * f = f * (x * bracketList x ts z) := by
      rw [mul_assoc, ih, ← mul_assoc, hx, mul_assoc]
    have h2 : bracketList x ts z * x * f = f * (bracketList x ts z * x) := by
      rw [mul_assoc, hx, ← mul_assoc, ih, mul_assoc]
    rw [bracketList_cons, sub_mul, smul_mul_assoc, h1, h2, mul_sub, mul_smul_comm]

/-- An element that commutes with `x` and `z` up to scalars commutes with their iterated
twisted commutators up to a scalar. -/
theorem bracketList_semiconj {x z g : A} {a b : k} (hx : g * x = a • (x * g))
    (hz : g * z = b • (z * g)) (ts : List k) :
    g * bracketList x ts z = (b * a ^ ts.length) • (bracketList x ts z * g) := by
  induction ts with
  | nil => simpa using hz
  | cons t ts ih =>
    have h1 : g * (x * bracketList x ts z) = (b * a ^ (ts.length + 1)) • (x * bracketList x ts z * g) := by
      calc g * (x * bracketList x ts z) = (g * x) * bracketList x ts z := (mul_assoc _ _ _).symm
        _ = a • (x * (g * bracketList x ts z)) := by rw [hx, smul_mul_assoc, mul_assoc]
        _ = (b * a ^ (ts.length + 1)) • (x * bracketList x ts z * g) := by
            rw [ih, mul_smul_comm, smul_smul, ← mul_assoc x]; congr 1; ring
    have h2 : g * (bracketList x ts z * x) = (b * a ^ (ts.length + 1)) • (bracketList x ts z * x * g) := by
      calc g * (bracketList x ts z * x) = (g * bracketList x ts z) * x := (mul_assoc _ _ _).symm
        _ = (b * a ^ ts.length) • (bracketList x ts z * (g * x)) := by
            rw [ih, smul_mul_assoc, mul_assoc]
        _ = (b * a ^ (ts.length + 1)) • (bracketList x ts z * x * g) := by
            rw [hx, mul_smul_comm, smul_smul, ← mul_assoc (bracketList x ts z)]; congr 1; ring
    rw [bracketList_cons, List.length_cons, mul_sub, mul_smul_comm, h1, h2, sub_mul, smul_sub,
      smul_mul_assoc, smul_comm]

/-- The commutator of `S (m + 1)` with a lowering element `f` such that
`x * f = f * x + c • (K - Kinv)` and `z * f = f * z`, where `K`, `Kinv` commute with `x` and
`z` up to the scalars `p`, `p'`, `r`, `r'` and `p * p' = 1`. -/
theorem bracketList_geometric_mul_same {x z f K Kinv : A} {p p' r r' c : k} (hpp : p * p' = 1)
    (hKx : K * x = p • (x * K)) (hKx' : Kinv * x = p' • (x * Kinv))
    (hKz : K * z = r • (z * K)) (hKz' : Kinv * z = r' • (z * Kinv))
    (hxf : x * f = f * x + c • (K - Kinv)) (hzf : z * f = f * z) (m : ℕ) :
    bracketList x (geometricTwists r p (m + 1)) z * f = f * bracketList x (geometricTwists r p (m + 1)) z +
      (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) •
        (bracketList x (geometricTwists r p m) z * Kinv) := by
  have hKS : ∀ m, K * bracketList x (geometricTwists r p m) z
      = (r * p ^ m) • (bracketList x (geometricTwists r p m) z * K) := fun m => by
    have h := bracketList_semiconj hKx hKz (geometricTwists r p m)
    rwa [length_geometricTwists] at h
  have hKS' : ∀ m, Kinv * bracketList x (geometricTwists r p m) z
      = (r' * p' ^ m) • (bracketList x (geometricTwists r p m) z * Kinv) := fun m => by
    have h := bracketList_semiconj hKx' hKz' (geometricTwists r p m)
    rwa [length_geometricTwists] at h
  -- the general step: from the commutator of `T` with `f` to that of `x * T - t • (T * x)`
  have step : ∀ (T T' : A) (t t' d : k), K * T = t • (T * K) → Kinv * T = t' • (T * Kinv) →
      T * f = f * T + d • (T' * Kinv) →
      (x * T - t • (T * x)) * f = f * (x * T - t • (T * x))
        + d • (x * T' * Kinv) - (t * d * p') • (T' * x * Kinv) + (c * (t - t')) • (T * Kinv) := by
    intro T T' t t' d hKT hKT' hTf
    have a1 : x * T * f = f * (x * T) + c • (K * T) - c • (Kinv * T) + d • (x * T' * Kinv) := by
      calc x * T * f = x * (T * f) := mul_assoc _ _ _
        _ = (x * f) * T + d • (x * T' * Kinv) := by
            rw [hTf]; simp only [mul_add, mul_smul_comm, mul_assoc]
        _ = f * (x * T) + c • (K * T) - c • (Kinv * T) + d • (x * T' * Kinv) := by
            rw [hxf]; simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, mul_assoc]; abel
    have a2 : T * x * f = f * (T * x) + c • (T * K) - c • (T * Kinv)
        + (d * p') • (T' * x * Kinv) := by
      calc T * x * f = T * (x * f) := mul_assoc _ _ _
        _ = (T * f) * x + c • (T * K) - c • (T * Kinv) := by
            rw [hxf]; simp only [mul_add, mul_smul_comm, mul_sub, smul_sub, mul_assoc]; abel
        _ = f * (T * x) + d • (T' * (Kinv * x)) + c • (T * K) - c • (T * Kinv) := by
            rw [hTf]; simp only [add_mul, smul_mul_assoc, mul_assoc]
        _ = f * (T * x) + c • (T * K) - c • (T * Kinv) + (d * p') • (T' * x * Kinv) := by
            rw [hKx']; simp only [mul_smul_comm, smul_smul, mul_assoc]; abel
    rw [sub_mul, smul_mul_assoc, a1, a2, hKT, hKT']
    simp only [mul_sub, mul_smul_comm, smul_smul, smul_add, smul_sub]
    module
  induction m with
  | zero =>
    have h := step z 0 r r' 0 hKz hKz' (by simpa using hzf)
    simp only [zero_smul, add_zero, mul_zero, sub_zero, zero_mul] at h
    simpa using h
  | succ m ih =>
    have hp : r * p ^ (m + 1) * p' = r * p ^ m := by
      rw [pow_succ, mul_assoc, mul_assoc, hpp, mul_one]
    have h := step _ _ _ _ _ (hKS (m + 1)) (hKS' (m + 1)) ih
    rw [geometricTwists_succ r p (m + 1), bracketList_cons, h, Finset.sum_range_succ _ (m + 1)]
    have e0 : bracketList x (geometricTwists r p (m + 1)) z * Kinv
        = x * bracketList x (geometricTwists r p m) z * Kinv
          - (r * p ^ m) • (bracketList x (geometricTwists r p m) z * x * Kinv) := by
      rw [geometricTwists_succ, bracketList_cons, sub_mul, smul_mul_assoc]
    rw [e0]
    have e1 : r * p ^ (m + 1) * (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) * p'
        = (c * ∑ s ∈ Finset.range (m + 1), (r * p ^ s - r' * p' ^ s)) * (r * p ^ m) := by
      rw [← hp]; ring
    rw [e1]
    module

/-- If the scalars `r * p ^ s - r' * p' ^ s`, `s < n`, sum to zero, the iterated twisted
commutator `S n` commutes with the lowering element `f` paired with `x`. -/
theorem bracketList_geometric_mul_same_comm {x z f K Kinv : A} {p p' r r' c : k} (hpp : p * p' = 1)
    (hKx : K * x = p • (x * K)) (hKx' : Kinv * x = p' • (x * Kinv))
    (hKz : K * z = r • (z * K)) (hKz' : Kinv * z = r' • (z * Kinv))
    (hxf : x * f = f * x + c • (K - Kinv)) (hzf : z * f = f * z) (n : ℕ)
    (hn : ∑ s ∈ Finset.range n, (r * p ^ s - r' * p' ^ s) = 0) :
    bracketList x (geometricTwists r p n) z * f = f * bracketList x (geometricTwists r p n) z := by
  cases n with
  | zero => simpa using hzf
  | succ m =>
    rw [bracketList_geometric_mul_same hpp hKx hKx' hKz hKz' hxf hzf m, hn, mul_zero, zero_smul,
      add_zero]

/-- The commutator of `S m` with a lowering element `f` such that `x * f = f * x` and
`z * f = f * z + c • (K - Kinv)`, where `K * x = s • (x * K)` and `Kinv * x = s' • (x * Kinv)`. -/
theorem bracketList_geometric_mul_other {x z f K Kinv : A} {p r s s' c : k}
    (hKx : K * x = s • (x * K)) (hKx' : Kinv * x = s' • (x * Kinv))
    (hxf : x * f = f * x) (hzf : z * f = f * z + c • (K - Kinv)) (m : ℕ) :
    bracketList x (geometricTwists r p m) z * f = f * bracketList x (geometricTwists r p m) z +
      c • ((∏ i ∈ Finset.range m, (1 - r * p ^ i * s)) • (x ^ m * K)
        - (∏ i ∈ Finset.range m, (1 - r * p ^ i * s')) • (x ^ m * Kinv)) := by
  induction m with
  | zero => simpa [smul_sub] using hzf
  | succ m ih =>
    rw [geometricTwists_succ, bracketList_cons, Finset.prod_range_succ, Finset.prod_range_succ]
    generalize bracketList x (geometricTwists r p m) z = T at ih ⊢
    generalize ∏ i ∈ Finset.range m, (1 - r * p ^ i * s) = a at ih ⊢
    generalize ∏ i ∈ Finset.range m, (1 - r * p ^ i * s') = a' at ih ⊢
    have a1 : x * T * f = f * (x * T) + (c * a) • (x ^ (m + 1) * K)
        - (c * a') • (x ^ (m + 1) * Kinv) := by
      calc x * T * f = x * (T * f) := mul_assoc _ _ _
        _ = (x * f) * T + (c * a) • (x ^ (m + 1) * K) - (c * a') • (x ^ (m + 1) * Kinv) := by
            rw [ih]
            simp only [mul_add, mul_smul_comm, mul_sub, smul_sub, smul_smul, pow_succ',
              mul_assoc]
            abel
        _ = f * (x * T) + (c * a) • (x ^ (m + 1) * K) - (c * a') • (x ^ (m + 1) * Kinv) := by
            rw [hxf, mul_assoc]
    have a2 : T * x * f = f * (T * x) + (c * a * s) • (x ^ (m + 1) * K)
        - (c * a' * s') • (x ^ (m + 1) * Kinv) := by
      calc T * x * f = T * (x * f) := mul_assoc _ _ _
        _ = (T * f) * x := by rw [hxf, mul_assoc]
        _ = f * (T * x) + (c * a) • (x ^ m * (K * x)) - (c * a') • (x ^ m * (Kinv * x)) := by
            rw [ih]
            simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, smul_smul, mul_assoc]
            abel
        _ = f * (T * x) + (c * a * s) • (x ^ (m + 1) * K)
              - (c * a' * s') • (x ^ (m + 1) * Kinv) := by
            rw [hKx, hKx']
            simp only [mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]
    rw [sub_mul, smul_mul_assoc, a1, a2]
    simp only [mul_sub, mul_smul_comm, smul_smul, smul_add, smul_sub]
    module

/-- If both products of the scalars `1 - r * p ^ i * s` and `1 - r * p ^ i * s'`, `i < n`,
vanish, the iterated twisted commutator `S n` commutes with the lowering element paired
with `z`. -/
theorem bracketList_geometric_mul_other_comm {x z f K Kinv : A} {p r s s' c : k}
    (hKx : K * x = s • (x * K)) (hKx' : Kinv * x = s' • (x * Kinv))
    (hxf : x * f = f * x) (hzf : z * f = f * z + c • (K - Kinv)) (n : ℕ)
    (hn : ∏ i ∈ Finset.range n, (1 - r * p ^ i * s) = 0)
    (hn' : ∏ i ∈ Finset.range n, (1 - r * p ^ i * s') = 0) :
    bracketList x (geometricTwists r p n) z * f = f * bracketList x (geometricTwists r p n) z := by
  rw [bracketList_geometric_mul_other hKx hKx' hxf hzf n, hn, hn', zero_smul, zero_smul, sub_zero,
    smul_zero, add_zero]

end QuantumGroup
