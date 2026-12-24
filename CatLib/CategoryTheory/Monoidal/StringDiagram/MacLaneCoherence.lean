/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:26:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLaneConditions
public import CatLib.CategoryTheory.Monoidal.StringDiagram.MacLaneSufficiency

/-! # The coherence criteria of Mac Lane (1963)

In each of the three settings we start with the given natural isomorphisms
and characterize equality of all parallel expanded instances on words
whose letters are distinct. The first two criteria need no identity object.
-/

@[expose] public section
noncomputable section
namespace CatLib.MacLane
open CategoryTheory TensorReassociation
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {A : TensorReassociation C}
  (i : ∀ X Y Z, IsIso (A.α X Y Z)) (s : A.Commutor)
  {K : C} (L : A.tensorLeft K ≅ 𝟭 C)

/-- Mac Lane, Theorem 3.1. Associativity is coherent exactly when
the pentagon commutes. -/
theorem associative_iff : Coherent (associative i) ↔ ∀ Z, A.PentagonAt Z := by
  refine ⟨fun h => h.pentagon, ?_⟩
  intro pent J c X Y x y f g
  exact associative_coherence i pent c

/-- Mac Lane, Theorem 4.2. A single hexagon suffices for an involution. -/
theorem commutative_iff : Coherent (commutative i s) ↔
    (∀ Z, A.PentagonAt Z) ∧ s.Involutive ∧ s.Hexagon := by
  refine ⟨fun h => ⟨h.pentagon, h.involutive s rfl, h.hexagon s rfl⟩, ?_⟩
  rintro ⟨pent, hs, hh⟩ J c X Y x y f g
  exact commutative_coherence i pent s hs hh c

/-- Mac Lane, Theorem 5.1, with equations (5.2) and both parts of (5.3).
Only the triangle is required to deduce coherence from the unit constraints. -/
theorem unital_iff : Coherent (unital i s L) ↔
    (∀ Z, A.PentagonAt Z) ∧ s.Involutive ∧ s.Hexagon ∧ s.UnitEquations L ∧ s.Triangle L := by
  refine ⟨fun h => ⟨h.pentagon, h.involutive s rfl, h.hexagon s rfl,
    h.unitEquations s rfl K rfl, h.triangle s rfl K rfl⟩, ?_⟩
  rintro ⟨pent, hs, hh, _, ht⟩ J c X Y x y f g
  exact unital_coherence i pent s hs hh L ht c

end CatLib.MacLane
