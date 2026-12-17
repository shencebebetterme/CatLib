/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:48:45 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Recognizing monoidal natural transformations at the tensor unit

The tensor comparison at `(𝟙,𝟙)` already forces compatibility with the
unit when the transformation is invertible there and the target is strong.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.LaxMonoidal] [G.Monoidal]

/-- If `τ(𝟙)` is invertible, the tensor square at `(𝟙,𝟙)` implies the unit square.
The source may be lax monoidal. -/
theorem unit_of_tensor_unit (τ : F ⟶ G) [IsIso (τ.app (𝟙_ C))]
    (h : μ F (𝟙_ C) (𝟙_ C) ≫ τ.app (𝟙_ C ⊗ 𝟙_ C) =
      (τ.app (𝟙_ C) ⊗ₘ τ.app (𝟙_ C)) ≫ μ G (𝟙_ C) (𝟙_ C)) :
    ε F ≫ τ.app (𝟙_ C) = ε G := by
  let I := 𝟙_ C
  let : (tensorRight (G.obj I)).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso (Functor.Monoidal.εIso G))
  apply (tensorRight (G.obj I)).map_injective
  change (ε F ≫ τ.app I) ▷ G.obj I = ε G ▷ G.obj I
  apply (cancel_mono (μ G I I ≫ G.map (λ_ I).hom)).mp
  apply (cancel_epi (𝟙_ D ◁ τ.app I)).mp
  rw [← left_unitality, leftUnitor_naturality, left_unitality F, Category.assoc,
    Category.assoc, τ.naturality, ← Category.assoc (μ F I I), h,
    ← tensorHom_def'_assoc, Category.assoc, ← Category.assoc (ε F ▷ F.obj I),
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- For a natural transformation invertible at `𝟙`, it suffices to check the
tensorators if the target is strong monoidal. -/
theorem isMonoidal_of_tensor (τ : F ⟶ G) [IsIso (τ.app (𝟙_ C))]
    (h : ∀ X Y, μ F X Y ≫ τ.app (X ⊗ Y) = (τ.app X ⊗ₘ τ.app Y) ≫ μ G X Y) :
    τ.IsMonoidal :=
  ⟨unit_of_tensor_unit τ (h _ _),h⟩

end CatLib
