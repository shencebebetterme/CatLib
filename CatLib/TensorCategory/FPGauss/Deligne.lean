/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
/-
The Frobenius–Perron Gauss sum of a Deligne product is the product of the Frobenius–Perron
Gauss sums.
-/
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.TensorCategory.FPdimCatEquivalence

@[expose] public section
open CatLib
/-! # The Frobenius–Perron Gauss sum of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section FPdim

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- **Frobenius–Perron dimensions in a Deligne product.** For a monoidal functor `T` exhibiting
a fusion category as the Deligne product of two fusion categories, the Frobenius–Perron
dimension of `T (X, Y)` is the product of those of `X` and `Y`. -/
theorem IsDeligneProduct.FPdim_map_prod [AdmitsFusion k C] [AdmitsFusion k D] [AdmitsFusion k E]
    (hT : IsDeligneProduct k T) (X : C) (Y : D) :
    FPdim (T.obj (X, Y)) = FPdim X * FPdim Y := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  let _ := AdmitsLocallyFinite.toAbelian k E
  have := hT.additive_fstFunctor
  have := hT.additive_sndFunctor
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k (fstFunctor T)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k (sndFunctor T)
  have e : T.obj (X, 𝟙_ D) ⊗ T.obj (𝟙_ C, Y) ≅ T.obj (X, Y) :=
    Functor.Monoidal.μIso T (X, 𝟙_ D) (𝟙_ C, Y) ≪≫ T.mapIso (Iso.prod (ρ_ X) (λ_ Y))
  rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_tensor k,
    ← FrobeniusPerron.FPdim_map_obj k k (fstFunctor T) X,
    ← FrobeniusPerron.FPdim_map_obj k k (sndFunctor T) Y]
  rfl

end FPdim

end CatLib.TensorCategory
