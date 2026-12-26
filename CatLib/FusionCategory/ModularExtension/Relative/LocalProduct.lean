/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.MapEquivalence
public import CatLib.FusionCategory.Witt.CenterCancellation
public import CatLib.FusionCategory.Witt.LocalDimension

@[expose] public section
open CatLib
/-!
# Condensation in one factor of a product

Let `r : P ⥤ R` be a braided functor of non-degenerate braided fusion categories and let `A` be a
condensable algebra in `P`.

* `CatLib.FusionCategory.RelativeProduct.isCondensable_obj`: the algebra `r A` is condensable.
* `CatLib.FusionCategory.RelativeProduct.centralize_free`: the free local module on an object that
  centralizes a local module centralizes that module.
* `CatLib.FusionCategory.RelativeProduct.FPdimCat_localMod_obj`: the dimensions of the local modules over `A`
  and over `r A` have the same ratio as those of `P` and `R`.

So if `R` is the Deligne product of `P` and another category, the local modules over `r A` are the
Deligne product of the local modules over `A` and that category.
-/

universe v u₁ u₂

open CategoryTheory MonoidalCategory Limits CatLib.TensorCategory CatLib.TensorCategory.LocalMod
open scoped Obj

namespace CatLib.FusionCategory.RelativeProduct

/-- The free module on an object that centralizes a local module centralizes that module. -/
theorem centralize_free {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : C} [MonObj A] [IsCommMonObj A]
    {V : C} (hV : Centralizes V A) {N : LocalMod A} (h : Centralizes V N.X) :
    Centralizes (free A V hV) N := by
  rw [centralize_iff] at h ⊢
  have := isIso_freeGen_whiskerRight_tensorπ V hV N
  have h1 : tensorπ (free A V hV) N ≫ (β_ (free A V hV) N).hom.1 =
      (β_ (free A V hV).X N.X).hom ≫ tensorπ N (free A V hV) := tensorπ_braiding _ _
  have h2 : tensorπ N (free A V hV) ≫ (β_ N (free A V hV)).hom.1 =
      (β_ N.X (free A V hV).X).hom ≫ tensorπ (free A V hV) N := tensorπ_braiding _ _
  refine hom_ext ((cancel_epi (freeGen V hV ▷ N.X ≫ tensorπ (free A V hV) N)).1 ?_)
  refine Eq.trans ?_ (Category.comp_id _).symm
  rw [comp_val, Category.assoc, reassoc_of% h1, h2,
    BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc]
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

variable {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [AdmitsFusion ℂ P]
  {R : Type u₂} [Category.{v} R] [Preadditive R] [Linear ℂ R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [AdmitsFusion ℂ R]

/-- A braided functor out of a non-degenerate braided fusion category takes condensable algebras to
condensable algebras, as it is fully faithful. -/
theorem isCondensable_obj (hP : HasTrivialMugerCenter P) (r : P ⥤ R) [r.Braided] [r.Additive]
    [r.Linear ℂ] {A : P} [MonObj A] (hA : IsCondensable ℂ A) : IsCondensable ℂ (r.obj A) := by
  have := AdmitsTensor.simple_unit ℂ R
  have : r.Faithful := faithful_of_monoidal ℂ r (id_nonzero _)
  have : r.Full := full_of_hasTrivialMugerCenter ℂ r hP (AdmitsTensor.unit_scalars (k := ℂ) (C := R)).2
  exact isCondensable_map A ℂ r hA

variable [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalLinear ℂ R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- If the dimension of `R` is `d` times that of `P`, then the dimension of the category of local
modules over `r A` is `d` times that of the category of local modules over `A`. -/
theorem FPdimCat_localMod_obj (hP : HasTrivialMugerCenter P) (hR : HasTrivialMugerCenter R)
    (r : P ⥤ R) [r.Braided] [r.Additive] [r.Linear ℂ] {A : P} [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable ℂ A) [AdmitsFusion ℂ (LocalMod A)] [AdmitsFusion ℂ (LocalMod (r.obj A))] {d : ℝ}
    (hd : fusionGlobalFPDim (C := R) ℂ = fusionGlobalFPDim (C := P) ℂ * d) :
    fusionGlobalFPDim (C := LocalMod (r.obj A)) ℂ = fusionGlobalFPDim (C := LocalMod A) ℂ * d := by
  have h1 := LocalMod.FPdimCat_mul_FPdim_sq ℂ hP hA
  have h2 := LocalMod.FPdimCat_mul_FPdim_sq ℂ hR (isCondensable_obj hP r hA)
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := P)
  have h3 : FPdim (r.obj A) = FPdim A := by
    let _ := AdmitsLocallyFinite.toAbelian ℂ P
    let _ := AdmitsLocallyFinite.toAbelian ℂ R
    obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian ℂ r
    exact FrobeniusPerron.FPdim_map_obj ℂ ℂ r A
  refine mul_right_cancel₀ (b := FPdim A ^ 2) (fun h => ?_) ?_
  · rw [h, mul_zero] at h1
    exact (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ P)).ne h1
  · rw [← h3, h2, hd, ← h1, h3]
    ring

end CatLib.FusionCategory.RelativeProduct
