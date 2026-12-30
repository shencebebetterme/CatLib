/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:39:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Cancellation for endomorphisms with finite-dimensional endomorphism space -/

@[expose] public section
namespace CatLib
open CategoryTheory Category

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X : C} [FiniteDimensional k (X ⟶ X)]

/-- Injectivity on endomorphisms already detects invertibility, without
an abelian or semisimple hypothesis on the ambient linear category. -/
theorem isIso_of_injective_rightComp (f : X ⟶ X)
    (h : Function.Injective (Linear.rightComp k X f)) : IsIso f := by
  obtain ⟨g,hg⟩ := LinearMap.injective_iff_surjective.mp h (𝟙 X)
  change g ≫ f = 𝟙 X at hg
  exact ⟨g,h (by change (f ≫ g) ≫ f = 𝟙 X ≫ f; rw [assoc,hg,comp_id,id_comp]),hg⟩

include k in
theorem isIso_of_mono_end (f : X ⟶ X) [Mono f] : IsIso f :=
  isIso_of_injective_rightComp k f (fun _ _ e => (cancel_mono f).mp e)

end CatLib
