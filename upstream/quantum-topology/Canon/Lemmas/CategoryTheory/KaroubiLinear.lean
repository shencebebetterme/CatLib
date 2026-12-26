/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Karoubi envelope of a linear category is linear: scalars act on the underlying morphisms.
Mathlib has the preadditive structure only.
-/
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section
namespace CategoryTheory.Idempotents.Karoubi

variable (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- The Karoubi envelope of an `R`-linear category is `R`-linear, the scalars acting on the
underlying morphisms. It is a definition and not an instance: a category that needs it
declares the instance for itself. -/
@[instance_reducible]
def linear : Linear R (Karoubi C) :=
  letI (P Q : Karoubi C) : SMul R (P ⟶ Q) :=
    ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul, f.comm]⟩⟩
  { homModule := fun P Q =>
      Function.Injective.module R (inclusionHom P Q) (fun _ _ => Hom.ext) fun _ _ => rfl
    smul_comp := fun _ _ _ _ _ _ => Hom.ext (Linear.smul_comp ..)
    comp_smul := fun _ _ _ _ _ _ => Hom.ext (Linear.comp_smul ..) }

end CategoryTheory.Idempotents.Karoubi
