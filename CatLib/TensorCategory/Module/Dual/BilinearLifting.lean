/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Existence
public import CatLib.CategoryTheory.Semisimple.Exact
/-
Natural transformations between right exact functors from finite semisimple categories to
vector spaces: epimorphisms have sections.
-/
public import CatLib.TensorCategory.Module.Dual.DeligneSemisimple
public import CatLib.TensorCategory.Module.Dual.DualHomFunctor
public import CatLib.TensorCategory.Module.Dual.Generation
public import CatLib.CategoryTheory.Abelian.AdjointFunctor

@[expose] public section
open CatLib
/-! # Lifting natural transformations of functors to vector spaces -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w

section Representable

variable (k : Type w) [Field k] {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  [∀ x y : Q, Module.Finite k (x ⟶ y)]

end Representable

section Semisimple

/-- Every monomorphism of a semisimple abelian category splits: its cokernel has a section, and
the complementary idempotent factors through the monomorphism. -/
theorem _root_.CatLib.HasSimpleBiproducts.isSplitMono_of_mono {C : Type*} [Category C] [Abelian C] [HasSimpleBiproducts C]
    {X Y : C} (i : X ⟶ Y) [Mono i] : IsSplitMono i := by
  have := HasSimpleBiproducts.isSplitEpi_of_epi (cokernel.π i)
  let s := section_ (cokernel.π i)
  have hs : s ≫ cokernel.π i = 𝟙 _ := IsSplitEpi.id (cokernel.π i)
  have he : (𝟙 Y - cokernel.π i ≫ s) ≫ cokernel.π i = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.id_comp, Category.comp_id, sub_self]
  let r : Y ⟶ X := Abelian.monoLift i (𝟙 Y - cokernel.π i ≫ s) he
  have hr : r ≫ i = 𝟙 Y - cokernel.π i ≫ s := Abelian.monoLift_comp _ _ _
  refine IsSplitMono.mk' ⟨r, ?_⟩
  rw [← cancel_mono i, Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
    cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]

variable (k : Type w) [Field k] {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]

end Semisimple

section Bilinear

variable (k : Type w) [Field k] [PerfectField k]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [AdmitsFiniteAbelian k M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [AdmitsFiniteAbelian k N]

end Bilinear

end CatLib.TensorCategory
