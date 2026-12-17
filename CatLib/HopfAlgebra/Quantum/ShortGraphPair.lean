/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:32:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraphSpecialization
public import CatLib.HopfAlgebra.Quantum.MinusculePair

/-! # Highest tensors from matching short strings

Choose a finite family of pairs of basis vectors, all of the same
dominant total weight. On each vanishing coordinate, the two arrows
of a matching pair cancel after the appropriate change of coefficient.
Only the vertices in this family need one-step strings.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.ShortGraph
open Lusztig MinusculeOrbit TensorProduct Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {ι Ω J : Type} (p : ShortGraph ι Ω)

/-- One-step strings along the chosen vertices. For a zero coordinate
of the target label, all nonzero steps must follow the specified matching. -/
structure Thin (a : ι → ℕ) (x : J → Ω) (r : ι → J → J) : Prop where
  bound : ∀ j i, -1 ≤ p.label (x j) i ∧ p.label (x j) i ≤ 1
  noSecond : ∀ s i j, p.second s i (x j) = none
  inactive : ∀ s i j, p.label (x j) i ≠ source s → p.arrow s i (x j) = none
  active : ∀ s i j, a i = 0 → p.label (x j) i = source s →
    p.arrow s i (x j) = some (x (r i j),0)

/-- Matched pairs with root coordinates for the signed torus character. -/
structure Matching [DecidableEq ι] (a : ι → ℕ) (J : Type) where
  x : J → Ω
  y : J → Ω
  r : ι → J → J
  z : J → ι → ℤ
  left : p.Thin a x r
  right : p.Thin a y r
  total : ∀ j i, p.label (x j) i + p.label (y j) i = (a i : ℤ)
  distinct : ∀ j l, x j = x l → j = l
  invol : ∀ i j, r i (r i j) = j
  reflect : ∀ i j, a i = 0 → p.label (x (r i j)) i = -p.label (x j) i
  shift : ∀ i j, a i = 0 → p.label (x j) i = -1 →
    ∀ l, z (r i j) l = z j l + (Pi.single i 1 : ι → ℤ) l

variable {p} {k : Type} [Field k] (D : Datum k ι) (h : p.Valid D.d D.A)
  [Fintype Ω] [DecidableEq Ω] {a : ι → ℕ}

local notation "X" => p.graded D h
local notation "B" => p.basis D h

namespace Thin
variable {x : J → Ω} {r : ι → J → J} (v : p.Thin a x r)
include v

theorem kills (s : Half) (i : ι) (j : J) (n : ℕ)
    (hn : (if p.label (x j) i = source s then 1 else 0) < n) :
    (p.representation D h).ρ (dp D s i n) (B (x j)) = 0 := by
  rw [dp_basis]
  match n with
  | 0 => omega
  | 1 => rw [column, v.inactive s i j (by split_ifs at hn <;> omega), vector]
  | 2 => rw [column, v.noSecond, vector]
  | _ + 3 => rw [column, vector]

theorem step (s : Half) (i : ι) (j : J) (hi : a i = 0) :
    (p.representation D h).ρ (dp D s i 1) (B (x j)) =
      if p.label (x j) i = source s then B (x (r i j)) else 0 := by
  rw [dp_basis, column]
  split
  next he =>
    rw [v.active s i j hi he, vector, pow_zero, one_smul]
    rfl
  next he => rw [v.inactive s i j he, vector]

end Thin

namespace Matching
variable [DecidableEq ι] [Fintype ι] [Fintype J] [CharZero k]
  (c : p.Matching a J)
local notation "M" => WeightModule.tensor (X) (X)

def term (j : J) : (M).obj.V :=
  Pair.scalar D (c.z j) • (M).p.basis (c.x j,c.y j)

def contraction : (M).obj.V := ∑ j, c.term D h j

theorem nonzero (j : J) (hj : ∀ i, c.z j i = 0) : c.contraction D h ≠ 0 := by
  classical
  intro e
  have eq := congrArg (fun v => (M).p.basis.repr v (c.x j,c.y j)) e
  simp only [contraction, term, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Basis.repr_self, Finsupp.single_apply, map_zero, Finsupp.zero_apply] at eq
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at eq
  · simp [Pair.scalar, hj] at eq
  · intro l _ hl
    rw [ite_eq_right (fun e => hl (c.distinct l j (congrArg Prod.fst e))), smul_zero]

theorem projected :
    (M).p.proj (fun i => (a i : ℤ)) (c.contraction D h) = c.contraction D h := by
  have e (j : J) : (M).p.degree (c.x j,c.y j) = fun i => (a i : ℤ) := funext (c.total j)
  simp only [contraction, term, map_sum, map_smul, WeightBasis.proj_basis, e, ite_true]

omit [Fintype J] in
theorem kill_term (s : Half) (i : ι) (j : J) (n : ℕ)
    (hn : (if p.label (c.x j) i = source s then 1 else 0) +
      (if p.label (c.y j) i = source s then 1 else 0) < n) :
    (M).obj.ρ (dp D s i n) (c.term D h j) = 0 := by
  rw [term, map_smul]
  refine Eq.trans (congrArg (Pair.scalar D (c.z j) • ·) ?_) (smul_zero _)
  change (FiniteModuleRep.tensor (p.representation D h) (p.representation D h)).ρ _
    (((B).tensorProduct (B)) (c.x j,c.y j)) = 0
  rw [Basis.tensorProduct_apply]
  exact kills_tensor D s i (c.left.kills D h s i j) (c.right.kills D h s i j) hn

omit [Fintype J] in
private theorem step (s : Half) (i : ι) (hi : a i = 0) (j : J) :
    (M).obj.ρ (dp D s i 1) (c.term D h j) =
      Pair.scalar D (c.z j) •
        (weight (D.param i) (leftExp s (p.label (c.y j) i)) •
          ((if p.label (c.x j) i = source s then B (c.x (c.r i j)) else 0) ⊗ₜ[k] B (c.y j)) +
        weight (D.param i) (rightExp s (p.label (c.x j) i)) •
          (B (c.x j) ⊗ₜ[k] (if p.label (c.y j) i = source s then B (c.y (c.r i j)) else 0))) := by
  rw [term, map_smul]
  change Pair.scalar D (c.z j) •
    (FiniteModuleRep.tensor (p.representation D h) (p.representation D h)).ρ _
      (((B).tensorProduct (B)) (c.x j,c.y j)) = _
  rw [Basis.tensorProduct_apply, step_tensor D s i (p.toral_basis D h _) (p.toral_basis D h _),
    c.left.step D h s i j hi, c.right.step D h s i j hi]

omit [Fintype J] in
private theorem cancel_neg (s : Half) (i : ι) (hi : a i = 0) (j : J)
    (hj : p.label (c.x j) i = -1) :
    (M).obj.ρ (dp D s i 1) (c.term D h j) +
      (M).obj.ρ (dp D s i 1) (c.term D h (c.r i j)) = 0 := by
  have hy : p.label (c.y j) i = 1 := by have := c.total j i; omega
  have hx' : p.label (c.x (c.r i j)) i = 1 := by rw [c.reflect i j hi, hj]; decide
  have hy' : p.label (c.y (c.r i j)) i = -1 := by have := c.total (c.r i j) i; omega
  have e : c.z (c.r i j) = c.z j + Pi.single i 1 := funext (c.shift i j hi hj)
  rw [c.step D h s i hi, c.step D h s i hi]
  cases s <;> simp [hj, hy, hx', hy', source, leftExp, rightExp, c.invol, e, Pair.scalar_step,
    weight_eq, smul_smul, mul_comm]

omit [Fintype J] in
theorem cancel (s : Half) (i : ι) (hi : a i = 0) (j : J) :
    (M).obj.ρ (dp D s i 1) (c.term D h j) +
      (M).obj.ρ (dp D s i 1) (c.term D h (c.r i j)) = 0 := by
  have b := c.left.bound j i
  have e := c.reflect i j hi
  rcases (show p.label (c.x j) i = -1 ∨ p.label (c.x j) i = 0 ∨ p.label (c.x j) i = 1
      by omega) with hj | hj | hj
  · exact c.cancel_neg D h s i hi j hj
  · have hy : p.label (c.y j) i = 0 := by have := c.total j i; omega
    have hy' : p.label (c.y (c.r i j)) i = 0 := by have := c.total (c.r i j) i; omega
    rw [c.kill_term, c.kill_term, add_zero] <;> cases s <;> simp [e, hj, hy, hy', source]
  · have g := c.cancel_neg D h s i hi (c.r i j) (by omega)
    rwa [c.invol, add_comm] at g

theorem kill_one (s : Half) (i : ι) (hi : a i = 0) :
    (M).obj.ρ (dp D s i 1) (c.contraction D h) = 0 := by
  let v := fun j => (M).obj.ρ (dp D s i 1) (c.term D h j)
  let e : Equiv.Perm J := ⟨c.r i, c.r i, c.invol i, c.invol i⟩
  have hz : (2 : k) • (∑ j, v j) = 0 := by
    rw [two_smul]
    nth_rw 2 [← Equiv.sum_comp e v]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => c.cancel D h s i hi j
  rw [contraction, map_sum]
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

theorem highest (j : J) (hj : ∀ i, c.z j i = 0) :
    GradedHighest a (M) (c.contraction D h) := by
  refine ⟨⟨⟨(M).hasWeight_of_proj (c.projected D h), ?_⟩, ?_⟩, c.nonzero D h j hj, c.projected D h⟩
  · intro i n hn
    by_cases g : a i = 0 ∧ n = 1
    · rw [g.2]
      exact c.kill_one D h .pos i g.1
    rw [contraction, map_sum]
    refine Finset.sum_eq_zero fun l _ => c.kill_term D h .pos i l n ?_
    have := c.total l i
    have := c.left.bound l i
    have := c.right.bound l i
    simp only [source]
    split_ifs <;> omega
  · intro i n hn
    by_cases g : a i = 0 ∧ n = 1
    · rw [g.2]
      exact c.kill_one D h .neg i g.1
    rw [contraction, map_sum]
    refine Finset.sum_eq_zero fun l _ => c.kill_term D h .neg i l n ?_
    have := c.total l i
    have := c.left.bound l i
    have := c.right.bound l i
    simp only [source]
    split_ifs <;> omega

end Matching
end CatLib.QuantumGroup.ShortGraph
