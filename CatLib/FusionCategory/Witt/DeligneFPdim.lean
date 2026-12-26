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
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.rep) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.rep) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.rep, p.2.rep)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hdec : ∀ Z : E, Nonempty (Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have hsimple : ∀ p, Simple (S p) := fun p =>
    simple_of_forall_decomposition o hs hdec p (hne p)
  let φ : SimpleClass C × SimpleClass D → SimpleClass E := fun p =>
    haveI := hsimple p
    SimpleClass.of (S p)
  have hφ : ∀ p, Nonempty ((φ p).rep ≅ S p) := fun p =>
    haveI := hsimple p
    SimpleClass.rep_iso (S p)
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · by_contra hpq
      exact (isEmpty_iso_of_homOrthogonal o hpq (hne p)).false
        ((hφ p).some.symm ≪≫ eqToIso (congrArg (fun z : SimpleClass E => z.rep) h) ≪≫
          (hφ q).some)
    · obtain ⟨DZ⟩ := hdec z.rep
      obtain ⟨p, ⟨e⟩⟩ := exists_iso_of_simple DZ
      exact ⟨p, SimpleClass.eq_of_nonempty_rep_iso ⟨(hφ p).some ≪≫ e⟩⟩
  rw [fusionGlobalFPDim, fusionGlobalFPDim, fusionGlobalFPDim, ← finsum_comp_equiv (Equiv.ofBijective φ hbij),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold fusionFPDim
  rw [Equiv.ofBijective_apply, FrobeniusPerron.FPdim_eq_of_iso (hφ (a, b)).some,
    hT.FPdim_map_prod a.rep b.rep, mul_pow]

end CatLib.TensorCategory
