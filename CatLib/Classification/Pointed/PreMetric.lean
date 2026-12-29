/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:08:03 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Labels

/-! # Premetric groups with sign characters, including degenerate forms

Extend the metric representatives by the degenerate ones. The sign orbits
are computed under the isometry group of the form. In particular two signs
on the same premetric group need not give separate ribbon classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Number of premetric forms up to isometry. The metric forms come first. -/
def braidedCount : Shape → ℕ
  | cyclicTwo => 4
  | cyclicFour => 8
  | kleinFour => 10
  | _ => 3

instance (s : Shape) : NeZero s.braidedCount := by constructor; cases s <;> decide

def ribbonCount (s : Shape) (i : Fin s.braidedCount) : ℕ :=
  if h : i.val < s.formCount then s.signCount ⟨i.val,h⟩ else
    match s with
    | cyclicTwo | cyclicFour => 2
    | cyclicThree | cyclicFive => 1
    | kleinFour => match i.val with
      | 5 => 2
      | 8 => 4
      | _ => 3

instance (s : Shape) (i : Fin s.braidedCount) : NeZero (s.ribbonCount i) := by
  constructor
  revert i
  cases s <;> decide +kernel

abbrev Signed (s : Shape) := Σ i : Fin s.braidedCount, Fin (s.ribbonCount i)

/-- The remaining triples on the Klein group are the trivial form, the
linear sign form, and the three degenerate forms with two odd entries. -/
def kleinDegenerate (i j : ℕ) : Klein.Coordinates :=
  let u : ZMod 2 := if j < 2 then 0 else 1
  let v : ZMod 2 := if j = 0 then 0 else 1
  match i with
  | 5 => (0,0,0,u,v)
  | 6 => (2,2,0,u,v)
  | 7 => (1,1,0,u,v)
  | 8 => (1,3,2,u,j)
  | _ => (3,3,0,u,v)

def degenerate : (s : Shape) → ℕ → ℕ → s.Coordinates
  | cyclicTwo => fun i j => (2*i,j)
  | cyclicThree => fun _ _ => (0,0)
  | cyclicFour => fun i j => (2*i,j)
  | kleinFour => kleinDegenerate
  | cyclicFive => fun _ _ => (0,0)

/-- The first rows of the extended table are exactly the modular rows. -/
def preTable (s : Shape) (a : s.Signed) : Table s.G s.modulus :=
  let i := a.1.val
  let j := a.2.val
  s.table (if i < s.formCount then s.row i j else s.degenerate i j)

theorem preTable_coherent (s : Shape) : ∀ a, (s.preTable a).Coherent := by
  cases s <;> decide +kernel

theorem preTable_nondegenerate (s : Shape) : ∀ a,
    (s.preTable a).Nondegenerate ↔ a.1.val < s.formCount := by
  cases s <;> decide +kernel

theorem preTable_positive (s : Shape) : ∀ i g, (s.preTable ⟨i,0⟩).sign g = 0 := by
  cases s <;> decide +kernel

theorem preTable_q (s : Shape) : ∀ a g, (s.preTable a).q g =
    (s.preTable ⟨a.1,0⟩).q g := by
  cases s <;> decide +kernel

/-- All premetric forms and order-two characters are included. -/
theorem preTable_complete (s : Shape) : ∀ c, (s.table c).Coherent →
    ∃ a i, (s.preTable a).Agrees (s.table c) (s.move i) := by
  cases s <;> decide +kernel

theorem preTable_unique (s : Shape) : ∀ a b i,
    (s.preTable a).Agrees (s.preTable b) (s.move i) → a = b := by
  cases s <;> decide +kernel

/-- For prescribed coordinates, classify without choosing the numbering
of the simple group when testing isometry. -/
theorem preMetric_classification (s : Shape) {H : Type*} [CommGroup H] [Finite H]
    (f : s.G ≃* H) (Q : PreMetricForm ℂ H) (χ : H →* ℂˣ) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃! a : s.Signed, ∃ e : s.G ≃* H, (s.preTable a).Describes Q χ e := by
  obtain ⟨c,hc⟩ := coordinates Q χ hχ (s := s) f
  obtain ⟨a,i,h⟩ := s.preTable_complete c hc.coherent
  have d := hc.change (s.aut i) h
  refine ⟨a,⟨_,d⟩,?_⟩
  rintro b ⟨e,hb⟩
  have he := hb.agrees d
  obtain ⟨j,hj⟩ := aut_complete (s := s) (e.trans ((s.aut i).trans f).symm)
  rw [hj] at he
  exact s.preTable_unique b a j he

end CatLib.LowRankPointed.Shape
