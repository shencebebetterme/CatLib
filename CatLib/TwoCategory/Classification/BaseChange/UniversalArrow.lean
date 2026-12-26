/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Universal arrows from linear functors on multifusion categories.
-/
public import CatLib.TwoCategory.Classification.BaseChange.Cone
public import CatLib.TensorCategory.BoundaryStrip.Representable

@[expose] public section
open CatLib
/-!
# Universal arrows from linear functors on multifusion categories

## Main results

* `CatLib.HigherCategory.MultifusionClassification.exists_isUniversalArrow`: there are universal arrows
  from a linear functor on a multifusion category to all objects.
-/

universe w u v₁ v₂

open CategoryTheory Opposite MonoidalCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

/-- There are universal arrows from a linear functor on a multifusion category to the objects of a
linear category with finite-dimensional spaces of morphisms. -/
theorem exists_isUniversalArrow {k : Type w} [Field k] [IsAlgClosed k] {E : Type v₁}
    [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [AdmitsMultifusion k E]
    {E' : Type v₂} [Category.{u} E'] [Preadditive E'] [Linear k E']
    [∀ a b : E', Module.Finite k (a ⟶ b)] (t : E ⥤ E') [t.Additive] [t.Linear k] (s : E') :
    ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε := by
  let P : Eᵒᵖ ⥤ ModuleCat.{u} k := t.op ⋙ (linearYoneda k E').obj s
  have h1 : P.Additive := ⟨fun {_ _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (congrArg (· ≫ x) t.map_add).trans (Preadditive.add_comp _ _ _ _ _ _))⟩
  have h2 (b : Eᵒᵖ) : Module.Finite k (P.obj b) :=
    inferInstanceAs (Module.Finite k (t.obj b.unop ⟶ s))
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := E)
  exact BoundaryStrip.exists_representing k P fun {_ _} r f =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (· ≫ x) (t.map_smul r f)).trans (Linear.smul_comp _ _ _ _ _ _))

end CatLib.HigherCategory.MultifusionClassification
