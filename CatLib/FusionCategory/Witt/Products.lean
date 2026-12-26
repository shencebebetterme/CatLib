/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Recognition of braided Deligne products by Frobenius–Perron dimensions.
-/
public import CatLib.TensorCategory.Center.FPdimCatSq
public import CatLib.TensorCategory.Presentable.CentralFunctor
public import CatLib.TensorCategory.Condensation.CenterFactorization
public import CatLib.TensorCategory.EssSurjFPdim
public import CatLib.TensorCategory.StrongFrobenius.Core
public import CatLib.FusionCategory.Witt.DeligneFPdim
public import CatLib.FusionCategory.Witt.FullyFaithful

@[expose] public section
open CatLib
/-! # Braided Deligne products of non-degenerate braided fusion categories -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [AdmitsFusion k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [AdmitsFusion k P]

include k in
/-- A fully faithful linear monoidal functor goes to a category of at least the same
Frobenius–Perron dimension. -/
theorem FPdimCat_le_of_fullyFaithful (F : C ⥤ P) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] : fusionGlobalFPDim (C := C) k ≤ fusionGlobalFPDim (C := P) k := by
  classical
  have hfin : Finite (SimpleClass P) := SimpleClass.finite_of_admits k P
  let _ : Fintype (SimpleClass P) := Fintype.ofFinite _
  rw [FPdimCat_eq_sum_essImage k F, fusionGlobalFPDim_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun a _ _ => sq_nonneg _

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory P] [CharZero k]

/-- **Recognition of a braided Deligne product.**  Let `i` be a braided linear functor to a
braided fusion category `P` out of a non-degenerate braided fusion category `C`, and `j` a fully
faithful one out of a braided fusion category `D`, with centralizing images.  If the
Frobenius–Perron dimension of `P` is the product of those of `C` and `D`, then
`(X, Y) ↦ i X ⊗ j Y` exhibits `P` as their Deligne product, compatibly with the braidings, and
`P` is non-degenerate if `D` is. -/
theorem isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful (i : C ⥤ P) (j : D ⥤ P) [i.Braided]
    [i.Additive] [i.Linear k] [j.Braided] [j.Additive] [j.Linear k] [j.Full] [j.Faithful]
    (hC : HasTrivialMugerCenter C) (h : ∀ X Y, Centralizes (i.obj X) (j.obj Y))
    (hd : fusionGlobalFPDim (C := P) k = fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k) :
    IsDeligneProduct k (i.prod j ⋙ tensor P) ∧ IsProdBraided (i.prod j ⋙ tensor P) ∧
      (HasTrivialMugerCenter D → HasTrivialMugerCenter P) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := P)
  have hP1 : 𝟙 (𝟙_ P) ≠ 0 := by
    have := AdmitsTensor.simple_unit k P
    exact id_nonzero _
  have hsc := (AdmitsTensor.unit_scalars (k := k) (C := P)).2
  have := faithful_of_monoidal k i hP1
  have := full_of_hasTrivialMugerCenter k i hC hsc
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, -⟩ := exists_isBraidedEquivalent_essImage k i
  have hKF : AdmitsFusion k i.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k i.essImage
  have hCK : IsBraidedEquivalent k C i.essImage.FullSubcategory :=
    ⟨I, hIb, IsFaithfulExactLinear.of_isEquivalence I, hIe⟩
  have hKM : HasTrivialMugerCenter i.essImage.FullSubcategory :=
    hCK.hasTrivialMugerCenter_iff.mp hC
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    i.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hKM)
  have hLF : AdmitsFusion k (braidedCentralizer i.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  have hmem : ∀ Y, braidedCentralizer i.essImage (j.obj Y) := by
    rintro Y W ⟨X, ⟨e⟩⟩
    exact Centralizes.of_iso_right e (h X Y).symm
  let I₀ : C ⥤ i.essImage.FullSubcategory := i.essImage.lift i i.obj_mem_essImage
  let J₀ : D ⥤ (braidedCentralizer i.essImage).FullSubcategory := (braidedCentralizer i.essImage).lift j hmem
  let hJm : J₀.Monoidal := SubcategoryLift.monoidal _ j hmem
  have hI₀a : I₀.Additive := SubcategoryLift.additive _ i _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear _ i _
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨i.essImage.isoMk W.property.getIso⟩⟩⟩
  have hJa : J₀.Additive := SubcategoryLift.additive _ j _
  have hJl : J₀.Linear k := SubcategoryLift.linear _ j _
  have hdims : fusionGlobalFPDim (C := P) k =
      fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := (braidedCentralizer i.essImage).FullSubcategory) k := by
    rw [FPdimCat_eq_of_isTensorEquivalent k hCK.isTensorEquivalent]
    exact hT.FPdimCat_eq_mul
  have hJe : J₀.EssSurj := essSurj_of_FPdimCat_le k J₀
    (mul_left_cancel₀ (FPdimCat_pos k C).ne' (hdims.symm.trans hd)).le
  refine ⟨hT.prod_comp k I₀ J₀, isProdBraided_prod_comp_tensor i j h, fun hD => ?_⟩
  refine (isNondegenerate_iff_hasTrivialMugerCenter k).mp (hiff.mpr ?_)
  have : J₀.IsEquivalence := { }
  let hJb : J₀.Braided :=
    { hJm with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := j) X Y }
  exact (isNondegenerate_iff_hasTrivialMugerCenter k).mpr
    ((IsBraidedEquivalent.hasTrivialMugerCenter_iff
      ⟨J₀, hJb, IsFaithfulExactLinear.of_isEquivalence (k := k) J₀, inferInstance⟩).mp hD)

/-- Two braided linear functors with centralizing images out of non-degenerate braided fusion
categories exhibit a product, which is then non-degenerate, as soon as the Frobenius–Perron
dimensions multiply. -/
theorem isDeligneProduct_of_FPdimCat_eq_mul (i : C ⥤ P) (j : D ⥤ P) [i.Braided] [i.Additive]
    [i.Linear k] [j.Braided] [j.Additive] [j.Linear k] (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) (h : ∀ X Y, Centralizes (i.obj X) (j.obj Y))
    (hd : fusionGlobalFPDim (C := P) k = fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k) :
    IsDeligneProduct k (i.prod j ⋙ tensor P) ∧ IsProdBraided (i.prod j ⋙ tensor P) ∧
      HasTrivialMugerCenter P := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := P)
  have hP1 : 𝟙 (𝟙_ P) ≠ 0 := by
    have := AdmitsTensor.simple_unit k P
    exact id_nonzero _
  have := faithful_of_monoidal k j hP1
  have := full_of_hasTrivialMugerCenter k j hD (AdmitsTensor.unit_scalars (k := k) (C := P)).2
  obtain ⟨hT, hb, hP⟩ := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k i j hC h hd
  exact ⟨hT, hb, hP hD⟩

end Braided

end CatLib.TensorCategory
