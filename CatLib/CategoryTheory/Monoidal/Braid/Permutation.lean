/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:01:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Free
public import CatLib.CategoryTheory.Monoidal.StringDiagram.DetectRoute

/-! # Braids and their permutations

The braid invariant refines the permutation invariant strictly. A double
crossing already distinguishes the two criteria on two strands.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory StringDiagram StringDiagram.Boundary
set_option backward.isDefEq.respectTransparency false

namespace ArtinBraid

/-- Signed number of elementary crossings. -/
def writhe (n : ℕ) : GroupOn n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem writhe_generator (n : ℕ) (i : Fin (n-1)) :
    writhe n (generator n i) = Multiplicative.ofAdd 1 := lift_generator ..

theorem generator_square_ne_one (n : ℕ) (i : Fin (n-1)) :
    generator n i * generator n i ≠ 1 := by
  intro h
  have e := congrArg (writhe n) h
  rw [map_mul, map_one, writhe_generator] at e
  exact (by decide : (1 : ℤ) + 1 ≠ 0) (congrArg Multiplicative.toAdd e)

end ArtinBraid

namespace Braid

theorem double_crossing_ne_id :
    (β_ strand strand).hom ≫ (β_ strand strand).hom ≠ 𝟙 _ := by
  rw [crossing]
  exact fun h => ArtinBraid.generator_square_ne_one 2 0 (congrArg artin h)

end Braid

namespace StringDiagram.StructuralPath
variable {I : Type*} {a b : Boundary I}

/-- The permutation is an invariant of the braid itself. -/
theorem route_of_braid (p q : StructuralPath I a b) (h : p.braid = q.braid) :
    p.route = q.route :=
  (p.types_iff q).mp (p.naturalIso_eq_of_braid (Type 0) q h)

/-- The converse fails even on two distinctly labelled wires. -/
theorem permutation_not_sufficient (i j : I) :
    let p := (swap (.wire i) (.wire j)).trans (swap (.wire j) (.wire i))
    let q := refl (.wire i ⋆ᵇ .wire j)
    p.route = q.route ∧ p.braid ≠ q.braid := by
  refine ⟨Equiv.ext fun k => ?_, fun h => Braid.double_crossing_ne_id ((braid_iff _ _).mp h)⟩
  change Unit ⊕ Unit at k
  cases k <;> rfl

/-- A braided category has the permutation form of coherence exactly
when every double crossing is trivial. -/
theorem permutation_coherence_iff (C : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] :
    (∀ {x y : Boundary Bool} (p q : StructuralPath Bool x y) (c : Bool → C),
      p.route = q.route → (p.iso c).hom = (q.iso c).hom) ↔
    ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  constructor
  · intro h X Y
    exact h ((swap (.wire false) (.wire true)).trans (swap _ _)) (.refl _)
      (fun b => if b then Y else X) (permutation_not_sufficient false true).1
  · intro h
    let : SymmetricCategory C := { symmetry := h }
    intro _ _ p q c e
    exact coherence_of_route c p q e

end StringDiagram.StructuralPath
end CatLib
