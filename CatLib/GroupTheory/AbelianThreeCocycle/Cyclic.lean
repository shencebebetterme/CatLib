/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Abelian 3-cocycles on cyclic groups.
-/
public import CatLib.GroupTheory.AbelianThreeCocycle.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
/-! # The abelian 3-cocycles of the cyclic groups -/

namespace groupCohomology

section Bicharacter

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The abelian 3-cocycle `(1, c)` of a bicharacter `c`. -/
def mulAbelianCocycles₃.ofBicharacter (c : G → G → A)
    (hl : ∀ a b d : G, c (a * b) d = c a d * c b d)
    (hr : ∀ a b d : G, c a (b * d) = c a b * c a d) : mulAbelianCocycles₃ G A :=
  ⟨(1, c), (isAbelianMulCocycle₃_one_left_iff c).2 ⟨hl, hr⟩⟩

end Bicharacter

variable {A : Type*} [CommGroup A]

section Cyclic

variable {n : ℕ} [NeZero n]

/-- The associator scalars of the cyclic abelian 3-cocycle of `ξ` on the cyclic group of order
`n`: `ω(a, b, c) = ξ ^ (n * a * ⌊(b + c) / n⌋)`, computed on the representatives of `a`, `b`,
`c` in `0, …, n - 1`. -/
def cyclicAssoc (ξ : A) (a b c : Multiplicative (ZMod n)) : A :=
  ξ ^ (n * (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n)))

/-- The braiding scalars of the cyclic abelian 3-cocycle of `ξ` on the cyclic group of order
`n`: `c(a, b) = ξ ^ (a * b)`, computed on the representatives of `a`, `b` in `0, …, n - 1`. -/
def cyclicBraid (ξ : A) (a b : Multiplicative (ZMod n)) : A :=
  ξ ^ (a.toAdd.val * b.toAdd.val)

theorem val_toAdd_mul (a b : Multiplicative (ZMod n)) :
    (a * b).toAdd.val + n * ((a.toAdd.val + b.toAdd.val) / n) = a.toAdd.val + b.toAdd.val := by
  rw [toAdd_mul, ZMod.val_add]
  exact Nat.mod_add_div _ _

theorem pow_eq_pow_of_eq_add {ξ : A} {m : ℕ} (h : ξ ^ m = 1) {L R : ℕ} (t : ℕ)
    (hLR : L = R + m * t) : ξ ^ L = ξ ^ R := by
  rw [hLR, pow_add, pow_mul, h, one_pow, mul_one]

/-- The carries of the addition of three residues do not depend on the bracketing. -/
theorem carry_add_carry (b c d : Multiplicative (ZMod n)) :
    (b.toAdd.val + c.toAdd.val) / n + ((b * c).toAdd.val + d.toAdd.val) / n =
      (c.toAdd.val + d.toAdd.val) / n + (b.toAdd.val + (c * d).toAdd.val) / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hbc := val_toAdd_mul b c
  have hcd := val_toAdd_mul c d
  have h1 : ((b * c).toAdd.val + d.toAdd.val) / n + (b.toAdd.val + c.toAdd.val) / n =
      (b.toAdd.val + c.toAdd.val + d.toAdd.val) / n := by
    rw [← Nat.add_mul_div_left _ _ hn]
    congr 1
    linear_combination hbc
  have h2 : (b.toAdd.val + (c * d).toAdd.val) / n + (c.toAdd.val + d.toAdd.val) / n =
      (b.toAdd.val + c.toAdd.val + d.toAdd.val) / n := by
    rw [← Nat.add_mul_div_left _ _ hn]
    congr 1
    linear_combination hcd
  exact (Nat.add_comm _ _).trans (h1.trans (h2.symm.trans (Nat.add_comm _ _)))

end Cyclic

end groupCohomology
