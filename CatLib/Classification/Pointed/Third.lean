/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:54:42 +08:00
-/
module

public import CatLib.Classification.Pointed.Cyclic
public import CatLib.Classification.Pointed.Klein
public import CatLib.Classification.Modular.Pointed.Tables

/-! # Automorphism orbits of third cohomology in orders two through five

At order five the two nonzero square orbits have representatives 1 and 2.
The three Klein signs are permuted by the full symmetric group. Their
number of minus signs thus gives four tensor classes.
-/

@[expose] public section
noncomputable section

namespace CatLib.LowRankPointed.Shape

/-- The exponents of the restrictions in fixed group coordinates. -/
def Third : Shape → Type
  | cyclicTwo => ZMod 2
  | cyclicThree => ZMod 3
  | cyclicFour => ZMod 4
  | kleinFour => Klein.Third
  | cyclicFive => ZMod 5

instance (s : Shape) : Fintype s.Third := by cases s <;> unfold Third <;> infer_instance

def associator : (s : Shape) → s.Third → s.G → s.G → s.G → ℂˣ
  | cyclicTwo => Cyclic.associator (n := 2)
  | cyclicThree => Cyclic.associator (n := 3)
  | cyclicFour => Cyclic.associator (n := 4)
  | kleinFour => Klein.associator
  | cyclicFive => Cyclic.associator (n := 5)

theorem law (s : Shape) (a : s.Third) : IsAssociatorCocycle (s.associator a) := by
  cases s
  · exact Cyclic.law (n := 2) a
  · exact Cyclic.law (n := 3) a
  · exact Cyclic.law (n := 4) a
  · exact Klein.law a
  · exact Cyclic.law (n := 5) a

theorem normalized (s : Shape) (a : s.Third) : IsNormalizedAssociator (s.associator a) := by
  cases s
  · exact Cyclic.normalized (n := 2) a
  · exact Cyclic.normalized (n := 3) a
  · exact Cyclic.normalized (n := 4) a
  · exact Klein.normalized a
  · exact Cyclic.normalized (n := 5) a

theorem fixed_coordinates (s : Shape) {ω : s.G → s.G → s.G → ℂˣ}
    (h : IsAssociatorCocycle ω) (u : IsNormalizedAssociator ω) :
    ∃! a, AssociatorCohomologous ω (s.associator a) := by
  cases s
  · exact Cyclic.existsUnique (n := 2) (by decide) h u
  · exact Cyclic.existsUnique (n := 3) (by decide) h u
  · exact Cyclic.existsUnique (n := 4) (by decide) h u
  · exact Klein.existsUnique h u
  · exact Cyclic.existsUnique (n := 5) (by decide) h u

def cyclicMatch {n : ℕ} (a b : ZMod n) (f : Cyclic n → Cyclic n) : Prop :=
  a = ((f (Cyclic.gen n)).toAdd.val * (f (Cyclic.gen n)).toAdd.val) • b

/-- A numerical test for the pullback action on the ordinary third cohomology. -/
def ThirdMatch : (s : Shape) → s.Third → s.Third → (s.G → s.G) → Prop
  | cyclicTwo => cyclicMatch (n := 2)
  | cyclicThree => cyclicMatch (n := 3)
  | cyclicFour => cyclicMatch (n := 4)
  | kleinFour => fun a b e => ∀ g, Klein.restriction a g = Klein.restriction b (e g)
  | cyclicFive => cyclicMatch (n := 5)

def cyclicDec {n : ℕ} (a b : ZMod n) (f : Cyclic n → Cyclic n) :
    Decidable (cyclicMatch a b f) := by unfold cyclicMatch; infer_instance

instance (s : Shape) (a b : s.Third) (f : s.G → s.G) : Decidable (s.ThirdMatch a b f) := by
  cases s
  · exact cyclicDec (n := 2) a b f
  · exact cyclicDec (n := 3) a b f
  · exact cyclicDec (n := 4) a b f
  · unfold ThirdMatch; infer_instance
  · exact cyclicDec (n := 5) a b f

theorem pull_iff (s : Shape) (a b : s.Third) (e : s.G ≃* s.G) :
    (s.law a).cohomologyClass = ((s.law b).comap e.toMonoidHom).cohomologyClass ↔
      s.ThirdMatch a b e := by
  rw [IsAssociatorCocycle.cohomologyClass_eq_iff]
  cases s
  · exact Cyclic.pull_iff (n := 2) (by decide) a b e
  · exact Cyclic.pull_iff (n := 3) (by decide) a b e
  · exact Cyclic.pull_iff (n := 4) (by decide) a b e
  · exact Klein.pull_iff a b e
  · exact Cyclic.pull_iff (n := 5) (by decide) a b e

def tensorCount : Shape → ℕ
  | cyclicTwo => 2
  | cyclicThree | cyclicFive => 3
  | cyclicFour | kleinFour => 4

instance (s : Shape) : NeZero s.tensorCount := by constructor; cases s <;> decide

/-- The orbit representatives are specified before any category is built. -/
def tensorRow : (s : Shape) → Fin s.tensorCount → s.Third
  | cyclicTwo => fun i => (i.val : ZMod 2)
  | cyclicThree => fun i => (i.val : ZMod 3)
  | cyclicFour => fun i => (i.val : ZMod 4)
  | kleinFour => fun i =>
    match i.val with
    | 0 => (0,0,0)
    | 1 => (0,0,1)
    | 2 => (0,1,1)
    | _ => (1,1,1)
  | cyclicFive => fun i => (i.val : ZMod 5)

private theorem orbit_exists (s : Shape) : ∀ a : s.Third,
    ∃ i j, s.ThirdMatch a (s.tensorRow i) (s.move j) := by
  cases s <;> decide +kernel

private theorem orbit_unique (s : Shape) : ∀ i j m,
    s.ThirdMatch (s.tensorRow i) (s.tensorRow j) (s.move m) → i = j := by
  cases s <;> decide +kernel

/-- Normalization and the cyclic restriction tests give an orbit for every
associator, including those with nontrivial unit constraints. -/
theorem third_exhaustive (s : Shape) {ω : s.G → s.G → s.G → ℂˣ} (h : IsAssociatorCocycle ω) :
    ∃ i, ∃ e : s.G ≃* s.G, h.cohomologyClass =
      ((s.law (s.tensorRow i)).comap e.toMonoidHom).cohomologyClass := by
  obtain ⟨η,hη,nη,gauge⟩ := h.exists_normalized
  obtain ⟨a,ha,_⟩ := s.fixed_coordinates hη nη
  obtain ⟨i,j,m⟩ := s.orbit_exists a
  exact ⟨i,s.aut j, ((h.cohomologyClass_eq_iff hη).mpr gauge).trans
    (((hη.cohomologyClass_eq_iff _).mpr ha).trans ((s.pull_iff _ _ _).mpr m))⟩

theorem third_unique (s : Shape) {i j : Fin s.tensorCount} (e : s.G ≃* s.G)
    (h : (s.law (s.tensorRow i)).cohomologyClass =
      ((s.law (s.tensorRow j)).comap e.toMonoidHom).cohomologyClass) : i = j := by
  obtain ⟨m,rfl⟩ := aut_complete e
  exact s.orbit_unique i j m ((s.pull_iff _ _ _).mp h)

end CatLib.LowRankPointed.Shape
