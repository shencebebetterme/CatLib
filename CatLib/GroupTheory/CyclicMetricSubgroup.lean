/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:50:45 +08:00
-/
module

public import CatLib.GroupTheory.CyclicMetric

/-! # The isotropic subgroup and its orthogonal complement -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open AbelianThreeCocycle

variable (N : ℕ) [NeZero N]

/-- The subgroup of multiples of `4N`. -/
def L : Subgroup (G N) := Subgroup.zpowers (degree N (4*N))

omit [NeZero N] in
theorem mul_index : 4*N * N = modulus N := by unfold modulus; ring

omit [NeZero N] in
theorem order_degree {a b : ℕ} (pos : 0 < a) (h : a * b = modulus N) :
    orderOf (degree N a) = b := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← degree_mul, degree_eq_one, h]
  · have e := pow_orderOf_eq_one (degree N a)
    rw [← degree_mul, degree_eq_one] at e
    exact Nat.dvd_of_mul_dvd_mul_left pos ((dvd_of_eq h).trans e)

theorem card_L : Nat.card (L N) = N := by
  rw [L, Nat.card_zpowers]
  exact order_degree N (by have := NeZero.pos N; positivity) (mul_index N)

omit [NeZero N] in
theorem dvd_rep_degree {d : ℕ} (h : d ∣ modulus N) (a : ℕ) :
    d ∣ rep N (degree N a) ↔ d ∣ a := by
  rw [rep_degree, Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h (a / modulus N)),
    Nat.mod_add_div]

theorem mem_L (a : G N) : a ∈ L N ↔ 4*N ∣ rep N a := by
  rw [L, ← mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    rw [← degree_mul, dvd_rep_degree N ⟨N, (mul_index N).symm⟩]
    exact dvd_mul_right _ _
  · rintro ⟨n, h⟩
    exact ⟨n, by dsimp only; rw [← degree_mul, ← h, degree_rep]⟩

theorem degree_mem_L (a : ℕ) : degree N a ∈ L N ↔ 4*N ∣ a :=
  (mem_L N _).trans (dvd_rep_degree N ⟨N, (mul_index N).symm⟩ _)

/-- The crossing itself, as well as its diagonal, is trivial on `L`. -/
theorem crossing_trivial {a b : G N} (ha : a ∈ L N) (hb : b ∈ L N) :
    (cocycle N).val.2 a b = 1 := by
  rw [crossing, (primitive N).pow_eq_one_iff_dvd]
  obtain ⟨x,hx⟩ := (mem_L N a).mp ha
  obtain ⟨y,hy⟩ := (mem_L N b).mp hb
  exact ⟨2*x*y, by rw [hx,hy]; unfold modulus; ring⟩

theorem isotropic {a : G N} (ha : a ∈ L N) : (form N).q a = 1 :=
  crossing_trivial N ha ha

/-- The carry in the associator is a multiple of the modulus, and every
element of `L` has even representative. Hence the subgroup algebra can
be taken with trivial multiplication cochain. -/
theorem associator_trivial {a : G N} (ha : a ∈ L N) (b c : G N) :
    (cocycle N).val.1 a b c = 1 := by
  obtain ⟨x,hx⟩ := (mem_L N a).mp ha
  obtain ⟨y,hy⟩ := carry N b c
  change root N ^ ((rep N a : ℤ) * ((rep N b : ℤ) + rep N c - rep N (b*c))) = 1
  rw [hy, hx, show ((↑(4*N*x) : ℤ) * ((modulus N : ℤ) * y)) =
    (2 * (modulus N : ℤ)) * (2 * N * x * y) by push_cast; ring,
    zpow_mul, period, one_zpow]

/-- A degree is orthogonal to the entire subgroup precisely when it
is divisible by `N`. -/
theorem orthogonal (a : G N) :
    (∀ b ∈ L N, polarization (form N).q a b = 1) ↔ N ∣ rep N a := by
  constructor
  · intro h
    have p : polarization (form N).q a (degree N (4*N)) = 1 :=
      h _ ((degree_mem_L N _).mpr dvd_rfl)
    rw [polar_one_iff, rep_degree, mul_comm] at p
    have t : modulus N ∣ (4*N) * rep N a := by
      have q := Nat.mod_add_div (4*N) (modulus N)
      calc
        modulus N ∣ ((4*N) % modulus N + modulus N * (4*N / modulus N)) * rep N a := by
          rw [add_mul]
          exact dvd_add p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        _ = _ := by rw [q]
    rw [← mul_index] at t
    exact Nat.dvd_of_mul_dvd_mul_left (by have := NeZero.pos N; positivity) t
  · rintro ⟨x,hx⟩ b hb
    rw [polar_one_iff]
    obtain ⟨y,hy⟩ := (mem_L N b).mp hb
    refine ⟨x*y, ?_⟩
    rw [hx, hy]
    unfold modulus
    ring

/-- The representative of a branch of the local quotient. -/
def label (i : ℕ) := degree N (N*i)

theorem label_orthogonal (i : ℕ) (b : G N) (hb : b ∈ L N) :
    polarization (form N).q (label N i) b = 1 := by
  apply (orthogonal N _).mpr _ b hb
  rw [label, dvd_rep_degree N (show N ∣ modulus N from
    ⟨4*N, by unfold modulus; ring⟩)]
  exact dvd_mul_right _ _

theorem label_mem_L (i : ℕ) : label N i ∈ L N ↔ 4 ∣ i := by
  rw [label, degree_mem_L, mul_comm 4 N]
  exact Nat.mul_dvd_mul_iff_left (NeZero.pos N)

omit [NeZero N] in
theorem label_add (i j : ℕ) : label N (i+j) = label N i * label N j := by
  simp only [label, mul_add, degree_add]

omit [NeZero N] in
theorem label_pow (i m : ℕ) : label N i ^ m = label N (i*m) := by
  simp only [label, ← degree_mul, mul_assoc]

theorem label_order (i : ℕ) : label N 1 ^ i ∈ L N ↔ 4 ∣ i := by
  rw [label_pow, one_mul, label_mem_L]

end CatLib.CyclicMetric
