/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Tower
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Order

@[expose] public section
/-! # Word coordinates for local Hecke operators

The standard basis of a tensor power is indexed by words. Swapping
letters and inserting a triple of letters are used for both the
seminormal and the quantum general linear actions. -/

namespace CatLib.HeckeAlgebra

namespace WordOperators

section Words

variable {R : Type*} [CommRing R] {I : Type*} {P : Type*}

/-- The basis vector of the free module on words attached to a word. -/
noncomputable def bas (f : P → I) : (P → I) →₀ R := Finsupp.single f 1

/-- Two linear maps on the free module on words agree when they agree on basis vectors. -/
theorem hom_ext_bas {M : Type*} [AddCommMonoid M] [Module R M]
    {A B : ((P → I) →₀ R) →ₗ[R] M} (h : ∀ f, A (bas f) = B (bas f)) : A = B :=
  Finsupp.lhom_ext' fun f => LinearMap.ext_ring (h f)

variable [DecidableEq P]

/-- Exchanging the letters at two positions twice gives the word back. -/
theorem comp_swap_swap (f : P → I) (u v : P) : (f ∘ Equiv.swap u v) ∘ Equiv.swap u v = f := by
  funext p
  simp

/-- Exchanges at two disjoint pairs of positions commute. -/
theorem comp_swap_comm (f : P → I) {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u)
    (hxv : x ≠ v) :
    (f ∘ Equiv.swap w x) ∘ Equiv.swap u v = (f ∘ Equiv.swap u v) ∘ Equiv.swap w x := by
  funext p
  simp only [Function.comp_apply]
  congr 1
  by_cases hpu : p = u
  · subst hpu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm,
      Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm, Equiv.swap_apply_left]
  by_cases hpv : p = v
  · subst hpv
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm,
      Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hpu hpv]
  by_cases hpw : p = w
  · subst hpw
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  by_cases hpx : p = x
  · subst hpx
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  rw [Equiv.swap_apply_of_ne_of_ne hpw hpx, Equiv.swap_apply_of_ne_of_ne hpu hpv]

/-- The word obtained from `f` by writing the letters `a`, `b`, `c` at the positions `u`, `v`,
`w`. -/
def put (f : P → I) (u v w : P) (a b c : I) : P → I := fun p =>
  if p = u then a else if p = v then b else if p = w then c else f p

/-- Writing back the letters that a word has at three positions does not change it. -/
theorem put_self (f : P → I) (u v w : P) : put f u v w (f u) (f v) (f w) = f := by
  funext p
  unfold put
  split_ifs with h1 h2 h3 <;> simp_all

/-- Exchanging the first two of three distinct positions exchanges the letters written there. -/
theorem put_swap_left (f : P → I) {u v : P} (huv : u ≠ v) (w : P) (a b c : I) :
    put f u v w a b c ∘ Equiv.swap u v = put f u v w b a c := by
  funext p
  simp only [Function.comp_apply, put]
  by_cases hpu : p = u
  · subst hpu
    simp [huv.symm]
  by_cases hpv : p = v
  · subst hpv
    simp [huv.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hpu hpv, hpu, hpv]

/-- Exchanging the last two of three distinct positions exchanges the letters written there. -/
theorem put_swap_right (f : P → I) {u v w : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c : I) : put f u v w a b c ∘ Equiv.swap v w = put f u v w a c b := by
  funext p
  simp only [Function.comp_apply, put]
  by_cases hpv : p = v
  · subst hpv
    simp [huv.symm, huw.symm, hvw.symm]
  by_cases hpw : p = w
  · subst hpw
    simp [huv.symm, huw.symm, hvw.symm]
  by_cases hpu : p = u
  · subst hpu
    simp [Equiv.swap_apply_of_ne_of_ne hpv hpw]
  simp [Equiv.swap_apply_of_ne_of_ne hpv hpw, hpu, hpv, hpw]

end Words

section Operators

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I] {P : Type*} [DecidableEq P]

/-- The diagonal coefficient of the exchange operator on a pair of letters. -/
def alpha (q : R) (c : I → R) (a b : I) : R :=
  if a = b then c a else if a < b then 0 else q - 1

/-- The off-diagonal coefficient of the exchange operator on a pair of letters. -/
def beta (s : R) (a b : I) : R := if a = b then 0 else s

/-- On a pair of equal letters the diagonal coefficient is the value of `c` at the letter. -/
theorem alpha_self (q : R) (c : I → R) (a : I) : alpha q c a a = c a := by simp [alpha]

/-- The diagonal coefficient vanishes on an increasing pair of letters. -/
theorem alpha_of_lt (q : R) (c : I → R) {a b : I} (h : a < b) : alpha q c a b = 0 := by
  simp [alpha, h.ne, h]

/-- The diagonal coefficient is `q - 1` on a decreasing pair of letters. -/
theorem alpha_of_gt (q : R) (c : I → R) {a b : I} (h : b < a) : alpha q c a b = q - 1 := by
  simp [alpha, h.ne', h.not_gt]

/-- The off-diagonal coefficient vanishes on a pair of equal letters. -/
theorem beta_self (s : R) (a : I) : beta s a a = 0 := by simp [beta]

/-- The off-diagonal coefficient is `s` on a pair of distinct letters. -/
theorem beta_of_ne (s : R) {a b : I} (h : a ≠ b) : beta s a b = s := by simp [beta, h]

/-- The off-diagonal coefficient is `s` on an increasing pair of letters. -/
theorem beta_of_lt (s : R) {a b : I} (h : a < b) : beta s a b = s := beta_of_ne s h.ne

/-- The off-diagonal coefficient is `s` on a decreasing pair of letters. -/
theorem beta_of_gt (s : R) {a b : I} (h : b < a) : beta s a b = s := beta_of_ne s h.ne'

/-- The off-diagonal coefficient is symmetric in the two letters. -/
theorem beta_comm (s : R) (a b : I) : beta s a b = beta s b a := by
  simp [beta, eq_comm]

/-- The exchange operator for the ordered pair of positions `u`, `v`: on a word with letters
`a` at `u` and `b` at `v` it is `c a` times the word if `a = b`, `s` times the exchanged word if
`a < b`, and `s` times the exchanged word plus `q - 1` times the word if `a > b`. -/
noncomputable def op (q s : R) (c : I → R) (u v : P) :
    ((P → I) →₀ R) →ₗ[R] ((P → I) →₀ R) :=
  Finsupp.linearCombination R fun f : P → I =>
    alpha q c (f u) (f v) • bas f + beta s (f u) (f v) • bas (f ∘ Equiv.swap u v)

/-- The value of the exchange operator on a basis vector. -/
theorem op_bas (q s : R) (c : I → R) (u v : P) (f : P → I) :
    op q s c u v (bas f) =
      alpha q c (f u) (f v) • bas f + beta s (f u) (f v) • bas (f ∘ Equiv.swap u v) := by
  simp [op, bas]

end Operators

/-- The position of the left strand of the `i`-th generator among `n` strands. -/
def posL {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The position of the right strand of the `i`-th generator among `n` strands. -/
def posR {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

section Entries

variable {R : Type*} [CommRing R] {I : Type*} {P : Type*}

/-- The coefficients of a basis vector. -/
theorem bas_apply [DecidableEq (P → I)] (f g : P → I) :
    (bas f : (P → I) →₀ R) g = if f = g then 1 else 0 := by
  simp [bas, Finsupp.single_apply]

/-- A coefficient of the image of a vector under a linear map is the combination of the
corresponding coefficients of the images of the basis vectors. -/
theorem apply_eq_sum (A : ((P → I) →₀ R) →ₗ[R] ((P → I) →₀ R)) (y : (P → I) →₀ R) (f : P → I) :
    A y f = y.sum fun g r => r * A (bas g) f := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.sum_add_index']
    · intro g
      simp
    · intro g r r'
      ring
  | single g r =>
    have h : (Finsupp.single g r : (P → I) →₀ R) = r • bas g := by simp [bas]
    rw [Finsupp.sum_single_index (by simp), h, map_smul, Finsupp.smul_apply, smul_eq_mul]

end Entries

section OpApply

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I] {P : Type*} [DecidableEq P]

/-- The coefficients of the image of a vector under the exchange operator. -/
theorem op_apply (q s : R) (c : I → R) (u v : P) (y : (P → I) →₀ R) (f : P → I) :
    op q s c u v y f =
      alpha q c (f u) (f v) * y f + beta s (f u) (f v) * y (f ∘ Equiv.swap u v) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]
    ring
  | single g r =>
    have h : (Finsupp.single g r : (P → I) →₀ R) = r • bas g := by simp [bas]
    rw [h, map_smul, op_bas]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, bas_apply, smul_eq_mul]
    have h1 : g ∘ Equiv.swap u v = f ↔ g = f ∘ Equiv.swap u v := by
      constructor
      · rintro rfl
        rw [comp_swap_swap]
      · rintro rfl
        rw [comp_swap_swap]
    by_cases hgf : g = f
    · subst hgf
      by_cases hg : g = g ∘ Equiv.swap u v
      · have hg' : g ∘ Equiv.swap u v = g := hg.symm
        simp only [ite_true, ite_eq_left hg, ite_eq_left hg']
        ring
      · have hg' : ¬ g ∘ Equiv.swap u v = g := fun h => hg h.symm
        simp only [ite_true, ite_eq_right hg, ite_eq_right hg']
        ring
    · by_cases hg : g = f ∘ Equiv.swap u v
      · have hg' : g ∘ Equiv.swap u v = f := h1.2 hg
        subst hg
        simp only [ite_eq_right hgf, ite_true, ite_eq_left hg', Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, beta_comm s (f v) (f u)]
        ring
      · have hg' : ¬ g ∘ Equiv.swap u v = f := fun h => hg (h1.1 h)
        simp only [ite_eq_right hgf, ite_eq_right hg, ite_eq_right hg']
        ring

end OpApply

end WordOperators
end CatLib.HeckeAlgebra
