/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:15:30 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.BoundaryColoring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul

/-! # Composition of partition diagrams

Glue two set partitions by identifying the common middle row. The equivalence
classes meeting an outer row define the composite partition. Each remaining
class can be colored independently. This gives the product formula for the
equality-pattern matrices in EGNO 9.12.1, including empty rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B C K : Type*}

/-- Regard a vertex of the first diagram as a vertex of the glued diagram. -/
def first : A ⊕ B → (A ⊕ C) ⊕ B := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

/-- Regard a vertex of the second diagram as a vertex of the glued diagram. -/
def second : B ⊕ C → (A ⊕ C) ⊕ B := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)

variable (P : Setoid (A ⊕ B)) (Q : Setoid (B ⊕ C))

/-- The generating identifications before taking equivalence closure. -/
inductive Edge : (A ⊕ C) ⊕ B → (A ⊕ C) ⊕ B → Prop
  | left (u v : A ⊕ B) (h : P.r u v) : Edge (first u) (first v)
  | right (u v : B ⊕ C) (h : Q.r u v) : Edge (second u) (second v)

/-- Connected blocks after gluing and before deleting the middle row. -/
abbrev Blocks := Quot (Edge P Q)

instance [Finite A] [Finite B] [Finite C] : Finite (Blocks P Q) :=
  by
    classical
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    let := Fintype.ofFinite C
    exact Finite.of_surjective _ (Quot.mk_surjective (r := Edge P Q))

/-- Map an outer vertex to its glued block. -/
def boundary (u : A ⊕ C) : Blocks P Q := Quot.mk _ (.inl u)

/-- The composite partition on the outer vertices. -/
def compose : Setoid (A ⊕ C) := Setoid.ker (boundary P Q)

/-- The number of blocks removed in composing the two diagrams. -/
def loops : ℕ := Nat.card (Interior (boundary P Q))

/-- A coloring is allowed to use the same color on distinct blocks. -/
def Respects {U : Type*} (S : Setoid U) (v : U → K) := ∀ a b, S.r a b → v a = v b

private theorem restrict_first (x : A → K) (y : B → K) (z : C → K) (i : A ⊕ B) :
    Sum.elim (Sum.elim x z) y (first i) = Sum.elim x y i := by cases i <;> rfl

private theorem restrict_second (x : A → K) (y : B → K) (z : C → K) (i : B ⊕ C) :
    Sum.elim (Sum.elim x z) y (second i) = Sum.elim y z i := by cases i <;> rfl

/-- Compatible middle rows are equivalent to colorings of all the glued blocks
which agree with both prescribed outer rows. -/
def middleEquiv (x : A → K) (z : C → K) :
    {y : B → K // Respects P (Sum.elim x y) ∧ Respects Q (Sum.elim y z)} ≃
      Extensions (boundary P Q) (Sum.elim x z) where
  toFun y := ⟨Quot.lift (Sum.elim (Sum.elim x z) y.val) (by
    intro u v h
    cases h with
    | left i j e => simpa only [restrict_first] using! y.property.1 i j e
    | right i j e => simpa only [restrict_second] using! y.property.2 i j e), fun _ => rfl⟩
  invFun f := by
    let y (i : B) := f.val (Quot.mk _ (Sum.inr i))
    have left (i : A ⊕ B) : f.val (Quot.mk _ (first i)) = Sum.elim x y i := by
      cases i with
      | inl a => exact f.property (Sum.inl a)
      | inr b => rfl
    have right (i : B ⊕ C) : f.val (Quot.mk _ (second i)) = Sum.elim y z i := by
      cases i with
      | inl b => rfl
      | inr c => exact f.property (Sum.inr c)
    exact ⟨y, fun i j e => (left i).symm.trans ((congrArg f.val (Quot.sound (.left i j e))).trans (left j)),
      fun i j e => (right i).symm.trans ((congrArg f.val (Quot.sound (.right i j e))).trans (right j))⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext j
    induction j using Quot.inductionOn with
    | _ u =>
      cases u with
      | inl i => exact (f.property i).symm
      | inr b => rfl

/-- The matrix in the equality-pattern basis, acting on row colorings. -/
def matrix {U V : Type*} (K R : Type*) [Zero R] [One R] (S : Setoid (U ⊕ V)) :
    Matrix (U → K) (V → K) R := fun x y => if Respects S (Sum.elim x y) then 1 else 0

/-- EGNO 9.12.1. Only the blocks disjoint from the outer two rows contribute powers
of the number of colors. The identity holds in every semiring. -/
theorem matrix_mul [Finite A] [Fintype B] [DecidableEq B] [Finite C] (K R : Type*) [Fintype K] [Semiring R] :
    matrix K R P * matrix K R Q = (Fintype.card K : R) ^ loops P Q • matrix K R (compose P Q) := by
  classical
  ext x z
  let good (y : B → K) := Respects P (Sum.elim x y) ∧ Respects Q (Sum.elim y z)
  have count := (Nat.card_congr (middleEquiv P Q x z)).trans
    (card_extensions (boundary P Q) (Sum.elim x z))
  change Nat.card {y // good y} = if Respects (compose P Q) (Sum.elim x z) then
    Nat.card K ^ loops P Q else 0 at count
  rw [Matrix.mul_apply]
  have term (y : B → K) : matrix K R P x y * matrix K R Q y z = if good y then 1 else 0 := by
    by_cases p : Respects P (Sum.elim x y) <;> by_cases q : Respects Q (Sum.elim y z) <;>
      simp [matrix, good, p, q]
  simp_rw [term]
  rw [← Finset.sum_filter]
  change (∑ _ ∈ Finset.univ.filter good, (1 : R)) = _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have card : (Finset.univ.filter good).card = Nat.card {y // good y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card, count]
  by_cases h : Respects (compose P Q) (Sum.elim x z) <;>
    simp [matrix, h, Matrix.smul_apply, smul_eq_mul, Nat.card_eq_fintype_card]

end CatLib.PartitionDiagram
