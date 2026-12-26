/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.WeakEquivalence.Laws
public import CatLib.HigherCategory.Infinity.RightAnodyne

@[expose] public section
/-! # Composition with a map over the base on spaces of maps over it -/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mapOver

variable {S T X X' X'' : SSet.{u}} (p : S ⟶ T) {q : X ⟶ T} {q' : X' ⟶ T} {q'' : X'' ⟶ T}

/-- Composition with a map over the base. -/
def postcomp (f : X ⟶ X') (hf : f ≫ q' = q) : mapOver p q ⟶ mapOver p q' where
  app n := ↾fun h ↦ ⟨h.1 ≫ f, by rw [Category.assoc, hf, h.2]⟩
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (Category.assoc _ _ _)

/-- Compositions compose. -/
theorem postcomp_comp (f : X ⟶ X') (hf : f ≫ q' = q) (g : X' ⟶ X'') (hg : g ≫ q'' = q') :
    postcomp p f hf ≫ postcomp p g hg = postcomp p (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.assoc _ _ _)

/-- Composition with the identity. -/
theorem postcomp_id (f : X ⟶ X) (hf : f ≫ q = q) (h : f = 𝟙 X) : postcomp p f hf = 𝟙 _ := by
  subst h
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.comp_id _)

end InfinityCat.mapOver
