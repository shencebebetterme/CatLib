/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, RingTheory.ZPlusRing.
-/
module
public import CatLib.RingTheory.ZPlusRing

@[expose] public section
/-! # `ℤ₊`-rings, based rings and fusion rings -/

open Module

variable {ι A : Type*} [Ring A]

/-- A **`ℤ₊`-ring**: a ring together with a `ℤ₊`-basis `b` such that the identity is a
combination of basis elements with non-negative coefficients.  The identity is not required
to be a basis element.

See more: egno-tensor-categories p.66 -/
def IsZPlusRing (b : Basis ι ℤ A) : Prop :=
  IsZPlusBasis b ∧ ∀ i, 0 ≤ b.repr 1 i

namespace ZPlusRingB

/-- The set `I₀` of indices of the basis elements that occur in the identity, that is whose
coefficient in `1` is not zero. -/
def unitIndices (b : Basis ι ℤ A) : Set ι :=
  {i | b.repr 1 i ≠ 0}

/-- The additive map `τ : A → ℤ` of formula (3.1): it sends `b i` to `1` when `i` lies in
`unitIndices b` and to `0` otherwise, so `τ x` is the sum of the coordinates of `x` at the
indices occurring in the identity. -/
noncomputable def tau (b : Basis ι ℤ A) : A →+ ℤ :=
  (b.constr ℤ ((unitIndices b).indicator fun _ => (1 : ℤ))).toAddMonoidHom

end ZPlusRingB

/-- A `ℤ₊`-ring with basis `b` is a **based ring** when the index set has an involution
`i ↦ i*` such that

* the additive map `∑ aᵢ • b i ↦ ∑ aᵢ • b (i*)` reverses products (being induced by an
  involution it is then an anti-involution of the ring), and
* `τ (b i * b j)` is `1` when `i = j*` and `0` otherwise, formula (3.2).

Only the existence of the involution is asked: a `ℤ₊`-ring has at most one.

See more: egno-tensor-categories p.66 -/
def IsBasedRing (b : Basis ι ℤ A) : Prop :=
  IsZPlusRing b ∧ ∃ star : ι → ι, Function.Involutive star ∧
    (∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x) ∧
    (∀ j, ZPlusRingB.tau b (b (star j) * b j) = 1) ∧
    ∀ i j, i ≠ star j → ZPlusRingB.tau b (b i * b j) = 0

/-- A **multifusion ring**: a based ring of finite rank.

See more: egno-tensor-categories p.67 -/
def IsMultifusionRing (b : Basis ι ℤ A) : Prop :=
  IsBasedRing b ∧ Finite ι

/-- A **fusion ring**: a based ring of finite rank whose identity is a basis element.

See more: egno-tensor-categories p.67 -/
def IsFusionRing (b : Basis ι ℤ A) : Prop :=
  IsBasedRing b ∧ (∃ i, b i = 1) ∧ Finite ι

/-- An **isomorphism of based rings**: a ring isomorphism `e : A ≃+* A'` that carries the
distinguished basis of `A` onto the distinguished basis of `A'`.

The two bases enter as the sets `S`, `S'` of their members, so that the notion applies to a
basis given as a family `b` (take `Set.range b`) and to one given as a set of elements, such
as the classes of the simple objects in a Grothendieck ring.  Nothing is asked of `S` and
`S'` themselves.

See more: egno-tensor-categories p.95 -/
def IsBasedRingIso {A A' : Type*} [Ring A] [Ring A'] (S : Set A) (S' : Set A')
    (e : A ≃+* A') : Prop :=
  e '' S = S'
