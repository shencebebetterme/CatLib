/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Universal arrows from linear functors on multifusion categories.
-/
public import CatLib.TwoCategory.Classification.BaseChange.Cone
public import CatLib.CategoryTheory.Semisimple.Representable

@[expose] public section
open CatLib
/-!
# Universal arrows from linear functors on multifusion categories

## Main results

* `CatLib.HigherCategory.MultifusionClassification.exists_isUniversalArrow`: there are universal arrows
  from a linear functor on a multifusion category to all objects.
-/

universe w u v₁ v₂

open CategoryTheory MonoidalCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

/-- There are universal arrows from a linear functor on a multifusion category to the objects of a
linear category with finite-dimensional spaces of morphisms. -/
theorem exists_isUniversalArrow {k : Type w} [Field k] [IsAlgClosed k] {E : Type v₁}
    [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [AdmitsMultifusion k E]
    {E' : Type v₂} [Category.{u} E'] [Preadditive E'] [Linear k E']
    [∀ a b : E', Module.Finite k (a ⟶ b)] (t : E ⥤ E') [t.Additive] [t.Linear k] (s : E') :
    ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := E)
  exact (Linear.IsFiniteSemisimple.of_admits k E).exists_universalArrow t s

end CatLib.HigherCategory.MultifusionClassification
