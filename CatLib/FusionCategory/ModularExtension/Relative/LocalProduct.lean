/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.LocalModule.FreeMonodromy
public import CatLib.TensorCategory.LocalModule.Map
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.FusionCategory.Witt.FullyFaithful
public import CatLib.FusionCategory.Witt.LocalDimension

@[expose] public section
open CatLib
/-!
# Condensation in one factor of a product

Let `r : P ⥤ R` be a braided functor of non-degenerate braided fusion categories and let `A` be a
condensable algebra in `P`.

* `CatLib.FusionCategory.RelativeProduct.isCondensable_obj`: the algebra `r A` is condensable.
* `CatLib.FusionCategory.RelativeProduct.FPdimCat_localMod_obj`: the dimensions of the local modules over `A`
  and over `r A` have the same ratio as those of `P` and `R`.

So if `R` is the Deligne product of `P` and another category, the local modules over `r A` are the
Deligne product of the local modules over `A` and that category.
-/

universe v u₁ u₂

open CategoryTheory MonoidalCategory Limits CatLib.TensorCategory CatLib.LocalModules
open scoped Obj

namespace CatLib.FusionCategory.RelativeProduct

variable {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [AdmitsFusion ℂ P]
  {R : Type u₂} [Category.{v} R] [Preadditive R] [Linear ℂ R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [AdmitsFusion ℂ R]

/-- A braided functor out of a non-degenerate braided fusion category takes condensable algebras to
condensable algebras, as it is fully faithful. -/
theorem isCondensable_obj (hP : HasTrivialMugerCenter P) (r : P ⥤ R) [r.Braided] [r.Additive]
    [r.Linear ℂ] {A : P} [MonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A) : IsConnectedEtaleAlgebraObject ℂ (r.obj A) := by
  have := AdmitsTensor.simple_unit ℂ R
  have : r.Faithful := faithful_of_monoidal ℂ r (id_nonzero _)
  have : r.Full := full_of_hasTrivialMugerCenter ℂ r hP (AdmitsTensor.unit_scalars (k := ℂ) (C := R)).2
  exact hA.map r (.ofFullyFaithful r)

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
    (hA : IsConnectedEtaleAlgebraObject ℂ A) [AdmitsFusion ℂ (LocalModules A)] [AdmitsFusion ℂ (LocalModules (r.obj A))] {d : ℝ}
    (hd : fusionGlobalFPDim (C := R) ℂ = fusionGlobalFPDim (C := P) ℂ * d) :
    fusionGlobalFPDim (C := LocalModules (r.obj A)) ℂ = fusionGlobalFPDim (C := LocalModules A) ℂ * d := by
  have h1 := LocalModules.globalFPDim_mul_sq ℂ hP hA
  have h2 := LocalModules.globalFPDim_mul_sq ℂ hR (isCondensable_obj hP r hA)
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
