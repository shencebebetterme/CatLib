/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:45:34 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Isomorphism classes of linear braided tensor functors -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- Strong braided tensor functors preserving linear combinations.
For symmetric source and target these are symmetric tensor functors.
There is no faithfulness or exactness assumption. -/
structure LinearBraidedFunctor (k : Type*) [CommRing k] (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] where
  toFunctor : C ⥤ D
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  [braided : toFunctor.Braided]

attribute [instance] LinearBraidedFunctor.additive LinearBraidedFunctor.linear
  LinearBraidedFunctor.braided

namespace LinearBraidedFunctor
variable (k : Type*) [CommRing k] (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

/-- Isomorphisms are required to respect the unit and tensorator. -/
def isomorphism : Setoid (LinearBraidedFunctor k C D) where
  r F G := ∃ e : F.toFunctor ≅ G.toFunctor, e.hom.IsMonoidal
  iseqv := by
    constructor
    · intro F
      exact ⟨Iso.refl _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.toFunctor))⟩
    · rintro F G ⟨e,h⟩
      exact ⟨e.symm,inferInstanceAs e.inv.IsMonoidal⟩
    · rintro F G H ⟨e,h⟩ ⟨f,l⟩
      exact ⟨e ≪≫ f,inferInstanceAs (e.hom ≫ f.hom).IsMonoidal⟩

/-- Linear braided tensor functors modulo monoidal natural isomorphism. -/
abbrev Classes := Quotient (isomorphism k C D)

end LinearBraidedFunctor
end CatLib
