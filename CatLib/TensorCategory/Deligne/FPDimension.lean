/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.TensorCategory.FPdimCatEquivalence

@[expose] public section
open CatLib
/-! # Frobenius–Perron dimensions for functors on pairs -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

/-- A strong monoidal functor on pairs multiplies FP dimensions whenever
both slices at the units are additive. The three ground fields and the
three morphism universes are independent. -/
theorem FPdim_map_prod_of_additive (k l r : Type*) [Field k] [Field l] [Field r]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]
    [Preadditive D] [Linear l D] [MonoidalCategory D] [AdmitsFusion l D]
    [Preadditive E] [Linear r E] [MonoidalCategory E] [AdmitsFusion r E]
    (T : C × D ⥤ E) [T.Monoidal] [(fstFunctor T).Additive] [(sndFunctor T).Additive]
    (X : C) (Y : D) :
    FPdim (T.obj (X, Y)) = FPdim X * FPdim Y := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts l (C := D)
  let := AdmitsLocallyFinite.toAbelian r E
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k (fstFunctor T)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian l (sndFunctor T)
  have e : T.obj (X, 𝟙_ D) ⊗ T.obj (𝟙_ C, Y) ≅ T.obj (X, Y) :=
    Functor.Monoidal.μIso T (X, 𝟙_ D) (𝟙_ C, Y) ≪≫ T.mapIso (Iso.prod (ρ_ X) (λ_ Y))
  rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_tensor r,
    ← FrobeniusPerron.FPdim_map_obj k r (fstFunctor T) X,
    ← FrobeniusPerron.FPdim_map_obj l r (sndFunctor T) Y]
  rfl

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
  let := hT.additive_fstFunctor
  let := hT.additive_sndFunctor
  exact FPdim_map_prod_of_additive k k k T X Y

end FPdim

/-- The Frobenius–Perron dimension of a Deligne product of fusion categories is the product of
the dimensions of the factors: its simple objects are the products `T (X, Y)` of simple objects,
of dimension `FPdim X * FPdim Y`. -/
theorem IsDeligneProduct.FPdimCat_eq_mul {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [AdmitsFusion k C] [AdmitsFusion k D] [AdmitsFusion k E]
    {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T) :
    fusionGlobalFPDim (C := E) k = fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  rw [fusionGlobalFPDim, fusionGlobalFPDim, fusionGlobalFPDim, ← finsum_comp_equiv hT.simpleEquiv,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold fusionFPDim
  rw [FrobeniusPerron.FPdim_eq_of_iso (hT.simpleEquivRepIso (a, b)),
    hT.FPdim_map_prod a.rep b.rep, mul_pow]

end CatLib.TensorCategory
