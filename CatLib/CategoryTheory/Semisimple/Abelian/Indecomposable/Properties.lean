/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.SemisimpleAbelian.Indecomposable.
-/
module
/-
Linear categories with regular morphisms, split idempotents and finite-dimensional
endomorphism spaces: decomposition into objects whose endomorphisms form a division
ring, and recognition of (multi)fusion categories without a list of simple objects.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion.Properties
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable

@[expose] public section
open CatLib
/-! # Decomposition into indecomposable objects in regular categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib.TensorCategory

universe w v u

section Recognition

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C]

variable [HasFiniteBiproducts C]

/-- A linear category with finite biproducts, split idempotents, regular morphisms and
finite-dimensional morphism spaces is locally finite. -/
theorem isLocallyFinite_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) : AdmitsLocallyFinite k C :=
  isLocallyFinite_of_schur k (fun S => ∀ f : S ⟶ S, f = 0 ∨ IsIso f)
    (isIso_of_regular_of_division hreg) (fun S T _ _ => hfin S T)
    (forall_bicone_of_regular k hreg fun X => hfin X X)

variable [MonoidalCategory C]

end Recognition

end SemisimpleAbelian
