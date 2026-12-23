/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:07:58 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.PermutationPower

/-! # The monoid of all finite permutations with the transposed block product -/

@[expose] public section

noncomputable section
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

/-- A permutation with its degree. Multiplication crosses the indices of the blocks. -/
structure Index where
  degree : ℕ
  perm : Equiv.Perm (Fin degree)

namespace Index

instance : One Index := ⟨⟨1, Equiv.refl _⟩⟩
instance : Mul Index := ⟨fun a b => ⟨a.degree * b.degree, cross a.perm b.perm⟩⟩

theorem ext (a b : Index) (e : a.degree = b.degree)
    (h : ∀ i j, i.val = j.val → (a.perm i).val = (b.perm j).val) :
    a = b := by
  obtain ⟨m, σ⟩ := a
  obtain ⟨n, τ⟩ := b
  change m = n at e
  subst n
  exact congrArg (Index.mk m) (Equiv.ext fun i => Fin.ext (h i i rfl))

theorem mul_val (a b : Index) (l : Fin (a*b).degree) (i : Fin b.degree) (j : Fin a.degree)
    (h : l.val = i.val * a.degree + j.val) :
    ((a*b).perm l).val = (a.perm j).val * b.degree + (b.perm i).val := by
  have e : l = Fin.cast (Nat.mul_comm _ _) (pack i j) := by
    apply Fin.ext
    change l.val = j.val + a.degree * i.val
    rw [h, Nat.mul_comm, Nat.add_comm]
  rw [e]
  change (cross a.perm b.perm _).val = _
  rw [cross_pack]
  change (b.perm i).val + b.degree * (a.perm j).val = _
  rw [Nat.mul_comm, Nat.add_comm]

theorem split (a b : Index) (l : Fin (a*b).degree) :
    ∃ (i : Fin b.degree) (j : Fin a.degree), l.val = i.val * a.degree + j.val := by
  obtain ⟨⟨i,j⟩, e⟩ := finProdFinEquiv.surjective
    (Fin.cast (Nat.mul_comm a.degree b.degree) l)
  refine ⟨i,j,?_⟩
  have w := congrArg Fin.val e
  change j.val + a.degree * i.val = l.val at w
  rw [← w, Nat.mul_comm, Nat.add_comm]

instance : Monoid Index where
  one_mul a := by
    apply ext _ _ (one_mul a.degree)
    intro l i e
    rw [mul_val 1 a l i 0 (by change _ = _ * 1 + 0; omega)]
    change 0 * _ + _ = _
    simp
  mul_one a := by
    apply ext _ _ (mul_one a.degree)
    intro l i e
    rw [mul_val a 1 l 0 i (by change _ = 0 * _ + _; simpa using e)]
    change _ * 1 + 0 = _
    simp
  mul_assoc a b c := by
    apply ext _ _ (mul_assoc a.degree b.degree c.degree)
    intro l r e
    obtain ⟨i, u, h⟩ := split (a*b) c l
    obtain ⟨j, k, h'⟩ := split a b u
    let v : Fin (b*c).degree := Fin.cast (Nat.mul_comm _ _) (pack i j)
    have hv : v.val = i.val * b.degree + j.val := by
      change j.val + b.degree * i.val = _
      rw [Nat.mul_comm, Nat.add_comm]
    have hr : r.val = v.val * a.degree + k.val := by
      rw [← e, h, h', hv]
      change i.val * (a.degree * b.degree) + _ = _
      ring
    rw [mul_val _ _ _ _ _ h, mul_val _ _ _ _ _ h', mul_val _ _ _ _ _ hr, mul_val _ _ _ _ _ hv]
    change _ = _ * (b.degree * c.degree) + _
    ring

/-- The power operation is a right action, written in composition order. -/
def act (k : Type*) [CommSemiring k] {H : Type*} [Semiring H] [Bialgebra k H] (a : Index) :
    H →ₗ[k] H := power k a.perm

theorem act_mul (a b : Index) (x : H) :
    act k (a*b) x = act k b (act k a x) := (iterate _ _ _).symm

theorem act_one (x : H) : act k 1 x = x := power_one _

end Index

end CatLib.Sweedler
