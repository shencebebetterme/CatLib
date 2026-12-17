/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:52:25 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.Algebra.Algebra.Operations

/-! # The word filtration of a Lie subspace

For EGNO 5.5.4, the generators span a subspace L closed under commutators.
Its word filtration is commutative to leading order, without any choice
of basis or dimension bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Primitive
open scoped Pointwise
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (L : Submodule k A)

/-- Products of at most n elements of L, including their linear combinations. -/
def words (n : ℕ) : Submodule k A := (1 ⊔ L) ^ n

@[simp] theorem words_zero : words L 0 = 1 := pow_zero _
@[simp] theorem words_one : words L 1 = 1 ⊔ L := pow_one _

theorem words_succ (n : ℕ) : words L (n + 1) = words L n ⊔ words L n * L := by
  rw [words, pow_succ, Submodule.mul_sup, mul_one]
  rfl

theorem words_mono : Monotone (words L) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [words_succ]
  exact le_sup_left

variable {L}

theorem mem_words_one {x : A} (hx : x ∈ L) : x ∈ words L 1 := by
  rw [words_one]
  exact Submodule.mem_sup_right hx

theorem mul_mem_words {x y : A} {n m : ℕ} (hx : x ∈ words L n) (hy : y ∈ words L m) :
    x * y ∈ words L (n + m) := by
  simpa only [words, pow_add] using Submodule.mul_mem_mul hx hy

theorem exists_mem_words {x : A} (hx : x ∈ Algebra.adjoin k (L : Set A)) :
    ∃ n, x ∈ words L n := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h => exact ⟨1, mem_words_one h⟩
  | algebraMap r => exact ⟨0, by rw [words_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, Submodule.add_mem _ (words_mono L (le_max_left _ _) hn)
      (words_mono L (le_max_right _ _) hm)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨_, hn⟩ := hx
    obtain ⟨_, hm⟩ := hy
    exact ⟨_, mul_mem_words hn hm⟩

/-- Taking the commutator with a generator preserves the filtration. -/
theorem commutator_mem_words (hc : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    {y : A} (hy : y ∈ L) {m : ℕ} {a : A} (ha : a ∈ words L m) :
    a * y - y * a ∈ words L m := by
  induction m generalizing a with
  | zero =>
    rw [words_zero, Submodule.mem_one] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [Algebra.commutes r y, sub_self]
    exact Submodule.zero_mem _
  | succ m ih =>
    rw [words_succ] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul, mul_add, add_sub_add_comm]
    refine Submodule.add_mem _ (words_mono L (Nat.le_succ m) (ih hu)) ?_
    refine Submodule.mul_induction_on (C := fun w => w * y - y * w ∈ words L (m + 1))
      hv ?_ ?_
    · intro b hb c hc'
      have eq : b * c * y - y * (b * c) =
          b * (c * y - y * c) + (b * y - y * b) * c := by
        rw [mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
        abel
      rw [eq]
      exact Submodule.add_mem _ (mul_mem_words hb (mem_words_one (hc c hc' y hy)))
        (mul_mem_words (ih hb) (mem_words_one hc'))
    · intro _ _ h h'
      rw [add_mul, mul_add, add_sub_add_comm]
      exact Submodule.add_mem _ h h'

end CatLib.Primitive
