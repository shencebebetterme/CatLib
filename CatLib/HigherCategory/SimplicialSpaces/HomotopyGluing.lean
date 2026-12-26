/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simplicial spaces on finite sets whose values glue up to homotopy.
-/
public import CatLib.HigherCategory.SimplicialSpaces.FiniteSets

@[expose] public section
/-!
# Gluing up to homotopy

Simplices on finite sets with one common element glue uniquely up to homotopy. It is enough to add
one element `n + 1` to `{0, …, n}` that is joined to `i`.

## Main definitions

* `CatLib.HigherCategory.FiniteSets.GluesUpToHomotopy`
-/

universe u

open CategoryTheory Opposite HigherCat

namespace CatLib.HigherCategory.FiniteSets

/-- Simplices on finite sets with one common element glue uniquely up to homotopy. -/
def GluesUpToHomotopy (A : FiniteSetsᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), IsHomotopyPullback
    (A.map (show (⟨n⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from Fin.castSucc).op)
    (A.map (show (⟨1⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from ![i.castSucc, Fin.last (n + 1)]).op)
    (A.map (point (S := ⟨n⟩) i).op) (A.map (point (S := ⟨1⟩) 0).op)

/-- The squares that glue simplices with one common element commute. -/
theorem map_castSucc_comp_map_point (A : FiniteSetsᵒᵖ ⥤ SSet.{u}) {n : ℕ} (i : Fin (n + 1)) :
    A.map (show (⟨n⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from Fin.castSucc).op ≫
        A.map (point (S := ⟨n⟩) i).op =
      A.map (show (⟨1⟩ : FiniteSets) ⟶ ⟨n + 1⟩ from ![i.castSucc, Fin.last (n + 1)]).op ≫
        A.map (point (S := ⟨1⟩) 0).op := by
  rw [← A.map_comp, ← A.map_comp]
  exact congrArg A.map (Quiver.Hom.unop_inj (funext fun _ => rfl))

end CatLib.HigherCategory.FiniteSets
