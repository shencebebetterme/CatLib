/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.WeakEquivalence.Biessential
/-
Morita contexts with one object have completions.
-/
public import CatLib.TwoCategory.Classification.Corners.Completion
public import CatLib.TwoCategory.Classification.Corners.Model
public import CatLib.TwoCategory.Classification.Frames.Transport

@[expose] public section
/-!
# Completions of Morita contexts with one object

The multifusion completion of a Morita context with one object is a Morita context, and weak
equivalences out of it reach all objects up to equivalence.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.exists_completion`: contexts with one object map to
  complete ones, naturally.
-/

universe u

open CategoryTheory Bicategory CatLib.TwoCategory CatLib.TensorCategory
open CatLib.HigherCategory.MultifusionClassification (InvertibleContext)
open CatLib.HigherCategory.MultifusionClassification.WittInvertible (generates_single)

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k]

/-- Morita contexts with one object are premultifusion. -/
theorem isPremultifusion_context (z : BimoduleContext k 0) :
    IsPremultifusion z.toCentralCat.toGrayCat := by
  obtain ⟨x, hx⟩ := z.isInvertible.exists_not_isZero 0 0
  refine ⟨z.isInvertible.isFiniteSemisimple 0 0, fun f => z.isInvertible.hasAdjoints f,
    z.isInvertible.hasDuals, 1, fun _ => x, fun y => ?_⟩
  obtain ⟨m, _, f, g, s, r, h⟩ := generates_single z.isInvertible x hx y
  exact ⟨m, fun _ => 0, f, g, s, r, h⟩

/-- **Morita contexts with one object have completions.** -/
theorem exists_completion [IsAlgClosed k] [CharZero k] :
    ∃ (Q : BimoduleContext k 0 ⥤ BimoduleContext k 0) (_ : 𝟭 _ ⟶ Q),
      ∀ z, isComplete (Q.obj z) := by
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion.{u} k (VecG.superVec k)
  let Q : BimoduleContext k 0 ⥤ BimoduleContext k 0 :=
    BimoduleContext.lift (BimoduleContext.forget ⋙ K)
      (fun z => by
        obtain ⟨h₁, h₂⟩ := hη z.toCentralCat (isPremultifusion_context z)
        have h := h₂.isFiniteSemisimpleTwoCategory
        refine InvertibleContext.of_isWeakEquivalence_source z.isInvertible (η.app z.toCentralCat)
          h₁ (fun i j => ?_) (fun {i j} => ?_) h₂.hasDuals
        · obtain rfl := Fin.eq_zero i
          obtain rfl := Fin.eq_zero j
          exact h.isFiniteSemisimple
        · obtain rfl := Fin.eq_zero i
          obtain rfl := Fin.eq_zero j
          exact h.adjoints.both)
      fun {z z'} θ => IsCompletion.isWeakEquivalence_map hη (isPremultifusion_context z)
        (isPremultifusion_context z') θ.2
  refine ⟨Q,
    { app := fun z => ⟨η.app z.toCentralCat, (hη _ (isPremultifusion_context z)).1⟩
      naturality := fun _ _ θ => Subtype.ext (η.naturality θ.1) }, fun z z' θ y => ?_⟩
  exact CatLib.TwoCategory.WeakEquivalence.exists_equivalence_of_generates (θ.1.functor.fn 0 0)
    (θ.2.isEquivalence 0 0) (hη _ (isPremultifusion_context z)).2.isFiniteSemisimpleTwoCategory
    (z'.isInvertible.isFiniteSemisimple 0 0) (fun f => z'.isInvertible.hasAdjoints f)
    (θ.2.generates 0 0 y)

end CatLib.HigherCategory.MultifusionClassification
