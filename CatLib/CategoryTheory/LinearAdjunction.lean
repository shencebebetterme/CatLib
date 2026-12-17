/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:34:19 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Linear Hom equivalences for adjunctions

For F ⊣ I, linearity of F makes the inverse adjunction map
Hom(b,I(Y)) → Hom(F(b),Y) linear by composition with the counit.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearAdjunction
open CategoryTheory

variable (k : Type*) [Semiring k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- Linearity of the left adjoint makes the inverse Hom bijection linear via the counit. -/
def homEquiv {F : D ⥤ C} {I : C ⥤ D} [F.Additive] [F.Linear k]
    (adj : F ⊣ I) (b : D) (Y : C) : (b ⟶ I.obj Y) ≃ₗ[k] (F.obj b ⟶ Y) where
  toAddEquiv := (adj.homAddEquiv b Y).symm
  map_smul' r f := by
    simp [Adjunction.homEquiv_counit]

end CatLib.LinearAdjunction
