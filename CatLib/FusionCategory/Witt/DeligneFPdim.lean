/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.FPGauss.Deligne

@[expose] public section
open CatLib
/-!
# The Frobenius–Perron dimension of a Deligne product

* `CatLib.TensorCategory.IsDeligneProduct.FPdimCat_eq_mul`: the Frobenius–Perron dimension of a Deligne
  product of fusion categories is the product of their dimensions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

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
