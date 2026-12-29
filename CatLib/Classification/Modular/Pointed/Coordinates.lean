/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:24:34 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Metric
public import CatLib.Classification.Modular.Pointed

/-! # Coordinates in orders two through five

The values at a generator determine both entries in the cyclic case.
On a Klein group the quadratic form is read off at all three nonzero
vectors and the sign at the two basis vectors. This gives a finite
search space *before* the metric condition or a choice of orbit is imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open Multiplicative AbelianThreeCocycle

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

variable {H : Type*} [CommGroup H] [Finite H] (Q : PreMetricForm ℂ H)
  (χ : H →* ℂˣ) (hs : ∀ x, χ x ^ 2 = 1)

namespace Cyclic

variable {n : ℕ} [NeZero n]

def gen (n : ℕ) : Cyclic n := ofAdd (1 : ZMod n)

theorem gen_pow_val (x : Cyclic n) : gen n ^ x.toAdd.val = x := by
  apply toAdd.injective
  simp [gen, nsmul_eq_mul]

theorem gen_pow_order (n : ℕ) [NeZero n] : gen n ^ n = 1 := by
  apply toAdd.injective
  simp [gen, nsmul_eq_mul]

abbrev Coordinates (n : ℕ) := ZMod (2*n) × ZMod 2

def table (a : Coordinates n) : Table (Cyclic n) (2*n) where
  q x := (x.toAdd.val * x.toAdd.val) • a.1
  sign x := x.toAdd.val • a.2

include hs in
theorem coordinates (e : Cyclic n ≃* H) : ∃ a, (table a).Describes Q χ e := by
  obtain ⟨u,hu⟩ := exists_root _ (q_pow_period Q (e (gen n)) n
    (by rw [← map_pow, gen_pow_order, map_one]))
  obtain ⟨v,hv⟩ := exists_root _ (hs (e (gen n)))
  refine ⟨(u,v), fun x => ?_, fun x => ?_⟩
  · change Q.toQuadraticForm.val (e x) = root ((x.toAdd.val * x.toAdd.val) • u)
    rw [root_nsmul, hu]
    change _ = Q.toQuadraticForm.val (e (gen n)) ^ _
    rw [← quadratic_pow, ← map_pow, gen_pow_val]
  · change χ (e x) = root (x.toAdd.val • v)
    rw [root_nsmul, hv, ← map_pow, ← map_pow, gen_pow_val]

end Cyclic

namespace Klein

def x : Klein := ofAdd (1,0)
def y : Klein := ofAdd (0,1)
def z : Klein := x*y

theorem cases : ∀ g : Klein, g = 1 ∨ g = x ∨ g = y ∨ g = z := by decide +kernel

theorem square : ∀ g : Klein, g ^ 2 = 1 := by decide +kernel

abbrev Coordinates := ZMod 4 × ZMod 4 × ZMod 4 × ZMod 2 × ZMod 2

/-- Values on the three nonzero elements, in the order `x,y,x*y`. -/
def triple {A : Type*} [Zero A] (a b c : A) (g : Klein) : A :=
  if g = x then a else if g = y then b else if g = z then c else 0

def table (a : Coordinates) : Table Klein 4 where
  q := triple a.1 a.2.1 a.2.2.1
  sign := triple a.2.2.2.1 a.2.2.2.2 (a.2.2.2.1 + a.2.2.2.2)

include hs in
theorem coordinates (e : Klein ≃* H) : ∃ a, (table a).Describes Q χ e := by
  have lift (g : Klein) : ∃ a : ZMod 4, root a = Q.q (e g) :=
    exists_root _ (q_pow_period Q (e g) 2 (by rw [← map_pow, square, map_one]))
  obtain ⟨a,ha⟩ := lift x
  obtain ⟨b,hb⟩ := lift y
  obtain ⟨c,hc⟩ := lift z
  obtain ⟨u,hu⟩ := exists_root _ (hs (e x))
  obtain ⟨v,hv⟩ := exists_root _ (hs (e y))
  refine ⟨(a,b,c,u,v), fun g => ?_, fun g => ?_⟩
  · rcases cases g with rfl|rfl|rfl|rfl
    · change Q.q (e 1) = root (0 : ZMod 4)
      rw [map_one, root_zero]
      exact quadratic_one Q.toQuadraticForm
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  · rcases cases g with rfl|rfl|rfl|rfl
    · change χ (e 1) = root (0 : ZMod 2)
      rw [map_one, map_one, root_zero]
    · exact hu.symm
    · exact hv.symm
    · change χ (e (x*y)) = root (u+v)
      rw [map_mul, map_mul, root_add, hu, hv]

end Klein

/-- The five possible groups of invertible simple classes. -/
inductive Shape
  | cyclicTwo | cyclicThree | cyclicFour | kleinFour | cyclicFive
  deriving DecidableEq

namespace Shape

instance : Fintype Shape :=
  ⟨{cyclicTwo, cyclicThree, cyclicFour, kleinFour, cyclicFive}, by intro s; cases s <;> simp⟩

def G : Shape → Type
  | cyclicTwo => Cyclic 2
  | cyclicThree => Cyclic 3
  | cyclicFour => Cyclic 4
  | kleinFour => Klein
  | cyclicFive => Cyclic 5

instance (s : Shape) : CommGroup s.G := by cases s <;> unfold G <;> infer_instance
instance (s : Shape) : Fintype s.G := by cases s <;> unfold G <;> infer_instance
instance (s : Shape) : DecidableEq s.G := by cases s <;> unfold G <;> infer_instance

def rank : Shape → ℕ
  | cyclicTwo => 2
  | cyclicThree => 3
  | cyclicFour | kleinFour => 4
  | cyclicFive => 5

@[simp] theorem card (s : Shape) : Nat.card s.G = s.rank := by
  rw [Nat.card_eq_fintype_card]
  cases s <;> decide +kernel

/-- The group shape is unique, including at order four. -/
theorem eq_of_equiv {s t : Shape} (e : s.G ≃* t.G) : s = t := by
  have h : s.rank = t.rank := s.card.symm.trans
    ((Nat.card_congr e.toEquiv).trans t.card)
  have h' : (∀ x : s.G, x ^ 2 = 1) ↔ (∀ y : t.G, y ^ 2 = 1) := by
    rw [e.surjective.forall]
    simp only [← map_pow, map_eq_one_iff e e.injective]
  revert h h'
  cases s <;> cases t <;> decide +kernel

theorem exists_equiv (H : Type*) [Group H] [Finite H] (lo : 2 ≤ Nat.card H)
    (hi : Nat.card H ≤ 5) : ∃ s : Shape, Nonempty (s.G ≃* H) := by
  obtain ⟨h2,h3,h4,h5⟩ := ModularData.nonempty_mulEquiv_of_card_le_five H
  have : Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 5 := by omega
  rcases this with h|h|h|h
  · exact ⟨cyclicTwo, (h2 h).map MulEquiv.symm⟩
  · exact ⟨cyclicThree, (h3 h).map MulEquiv.symm⟩
  · rcases h4 h with c|v
    · exact ⟨cyclicFour, c.map MulEquiv.symm⟩
    · exact ⟨kleinFour, v.map MulEquiv.symm⟩
  · exact ⟨cyclicFive, (h5 h).map MulEquiv.symm⟩

def modulus : Shape → ℕ
  | cyclicTwo | kleinFour => 4
  | cyclicThree => 6
  | cyclicFour => 8
  | cyclicFive => 10

instance (s : Shape) : NeZero s.modulus := by cases s <;> constructor <;> decide

def Coordinates : Shape → Type
  | cyclicTwo => Cyclic.Coordinates 2
  | cyclicThree => Cyclic.Coordinates 3
  | cyclicFour => Cyclic.Coordinates 4
  | kleinFour => Klein.Coordinates
  | cyclicFive => Cyclic.Coordinates 5

instance (s : Shape) : Fintype s.Coordinates := by
  cases s <;> unfold Coordinates <;> infer_instance

def table : (s : Shape) → s.Coordinates → Table s.G s.modulus
  | cyclicTwo => Cyclic.table
  | cyclicThree => Cyclic.table
  | cyclicFour => Cyclic.table
  | kleinFour => Klein.table
  | cyclicFive => Cyclic.table

include hs in
theorem coordinates {s : Shape} (e : s.G ≃* H) : ∃ a, (s.table a).Describes Q χ e := by
  cases s
  · exact Cyclic.coordinates Q χ hs (n := 2) e
  · exact Cyclic.coordinates Q χ hs (n := 3) e
  · exact Cyclic.coordinates Q χ hs (n := 4) e
  · exact Klein.coordinates Q χ hs e
  · exact Cyclic.coordinates Q χ hs (n := 5) e

end Shape
end CatLib.LowRankPointed
