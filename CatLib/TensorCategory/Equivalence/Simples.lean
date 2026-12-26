/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
/-
Classes of simple objects, rank and fusion multiplicities under equivalences.
-/
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.SimpleClassInvolution

@[expose] public section
open CatLib
/-! # Simple classes, rank and fusion multiplicities under an equivalence -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Fusion

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A fully faithful linear functor preserves the dimensions of the morphism spaces. -/
theorem finrank_hom_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (X Y : C) : Module.finrank k (F.obj X ⟶ F.obj Y) = Module.finrank k (X ⟶ Y) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := Y))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

variable [MonoidalCategory C] [MonoidalCategory D]

end Fusion

end CatLib.TensorCategory
