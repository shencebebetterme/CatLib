/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative
public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalAlgebra
public import CatLib.TensorCategory.ModularDeligneProduct
public import CatLib.TensorCategory.StrongFrobenius.Core
public import CatLib.FusionCategory.Witt.LocalDimension

@[expose] public section
open CatLib
/-! # The dimension of the relative product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃ u₄ u₅ u₆

namespace CatLib.FusionCategory

namespace RelativeProduct

open CatLib.TensorCategory CatLib.TensorCategory.CanonicalAlgebra CatLib.FusionCategory

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
  [AdmitsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [AdmitsFusion ℂ P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  (T : M × N ⥤ P) [T.Monoidal]

/-- The dimension of a gluing algebra is that of the symmetric category. -/
theorem FPdim_eq_of_isGluingAlgebra (hT : IsDeligneProduct ℂ T) {A : P} [MonObj A]
    (hA : IsGluingAlgebra (ι.prod κ ⋙ T) A) : FPdim A = fusionGlobalFPDim (C := E) ℂ := by
  classical
  let _ := CanonicalAlgebra.fintypeSimpleClass E
  let _ : RigidCategory E := AdmitsMultitensor.rigidCategory ℂ E
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ P
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  obtain ⟨i, -⟩ := exists_glue_iso ι κ T hA
  let e := Fintype.equivFin (CatLib.SimpleClass E)
  let S : Fin (Fintype.card (CatLib.SimpleClass E)) → P := fun i =>
    summand (pairFunctor (RevBraided.toRev ι) κ (revRev T))
      (fun c : CatLib.SimpleClass E => c.rep) (fun c : CatLib.SimpleClass E => (c.rep)ᘁ)
      (e.symm i)
  let φ : ⨁ S ≅ glue ι κ T := biproduct.whiskerEquiv e.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso (φ ≪≫ i)]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [fusionGlobalFPDim_eq_sum, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := AdmitsLocallyFinite.toAbelian ℂ E
  let _ := AdmitsLocallyFinite.toAbelian ℂ M
  let _ := AdmitsLocallyFinite.toAbelian ℂ N
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := E)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian ℂ ι
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian ℂ κ
  change FPdim (T.obj (ι.obj ((e.symm i).rep)ᘁ, κ.obj (e.symm i).rep)) = _
  rw [hT.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj ℂ ℂ ι, FrobeniusPerron.FPdim_map_obj ℂ ℂ κ,
    show FPdim (((e.symm i).rep)ᘁ : E) = FPdim (e.symm i).rep from
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (e.symm i).rep
        (((e.symm i).rep)ᘁ : E), sq]

end RelativeProduct

open CatLib.TensorCategory

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₆} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {Z : Type u₅} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [AdmitsFusion ℂ Z]
  {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided] {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided]
  {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]

end CatLib.FusionCategory
