/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.Dimension
public import CatLib.FusionCategory.ModularExtension.Relative.ThreeFactors
public import CatLib.FusionCategory.ModularExtension.Minimal.Model
public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalFrame
public import CatLib.FusionCategory.ModularExtension.Relative.Centralizing
public import CatLib.FusionCategory.ModularExtension.Relative.DimensionCriterion
public import CatLib.FusionCategory.ModularExtension.Relative.Recognition
public import CatLib.FusionCategory.ModularExtension.Relative.RevLift

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Relative products of minimal extensions exist

Let `C` be a braided fusion category over `ℂ` with Müger centre `E`.  A minimal extension of `C` and
a minimal extension of `E` have a relative product over `E`, and it is a minimal extension of `C`
(`CatLib.FusionCategory.exists_isRelativeProduct`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib.TensorCategory CatLib.TensorCategory.LocalMod CatLib.FusionCategory.RelativeProduct

universe v u₀ u u₁ u₂

namespace CatLib.FusionCategory

section Free

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [AdmitsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {P : Type (max 1 u₁ u₂)} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (η : E ⥤ C) [η.Braided] [η.Additive] [η.Linear ℂ]
  (ι : C ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full]
  (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
  (hd : ∀ c, Centralizes ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T))

/-- The free local modules over the canonical algebra are full and faithful on `C`. -/
theorem full_and_faithful_freeFunctor_glue :
    (freeFunctor (ι ⋙ fstFunctor T) hd).Full ∧ (freeFunctor (ι ⋙ fstFunctor T) hd).Faithful := by
  have hA := (isCondensable_glue (η ⋙ ι) κ T hb.out).2.1
  obtain ⟨i, -⟩ := freeFunctor_revLift (ι ⋙ fstFunctor T) hd hA
  let K : M ⥤ ProjMod (glue (η ⋙ ι) κ T) :=
    fstFunctor T ⋙ ProjMod.central _ ⋙ Center.forget _
  let R := RevBraided.toRev (freeFunctor (ι ⋙ fstFunctor T) hd)
  let L := revLift hA ⋙ Center.forget _
  obtain ⟨-, -, h1, h2⟩ :=
    canonicalAlgebra.isCentralEmbedding_fst (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
  have : K.Full := h1
  have : K.Faithful := h2
  have : L.Faithful := (revLift_embedding hA).faithful
  let i' : ι ⋙ K ≅ R ⋙ L := i
  have : (R ⋙ L).Full := .of_iso i'
  have : (R ⋙ L).Faithful := .of_iso i'
  exact ⟨show R.Full from .of_comp_faithful R L, show R.Faithful from .of_comp R L⟩

end Free

/-- **Relative products exist.**  A minimal extension of `C` and a minimal extension of its Müger
centre `E` have a relative product over `E` that is a minimal extension of `C`. -/
theorem exists_isRelativeProduct {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ E] [AdmitsFusion ℂ C]
    (s : MugerCenterEmbedding ℂ E C) (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) :
    ∃ E₃ : MinimalExtension C, IsRelativeProduct s.F (𝟭 E) E₁.ι E₂.ι E₃.ι (s.F ⋙ E₃.ι) := by
  let η := s.F
  have := s.ff.full
  have := s.ff.faithful
  have h := s.essImage_eq
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let _ : RigidCategory E := AdmitsMultitensor.rigidCategory ℂ E
  have hM := E₁.isMinimalExtension.hasTrivialMugerCenter
  have hN := E₂.isMinimalExtension.hasTrivialMugerCenter
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ := exists_isDeligneProduct hM hN
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ P
  have : MonoidalPreadditive P := AdmitsMultitensor.monoidalPreadditive ℂ
  have : MonoidalLinear ℂ P := AdmitsMultitensor.monoidalLinear
  have := AdmitsMultitensor.hasCoequalizers ℂ P
  have := AdmitsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := AdmitsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have hd (c : C) : Centralizes ((E₁.ι ⋙ fstFunctor T).obj c) (glue (η ⋙ E₁.ι) E₂.ι T) :=
    have hb' : IsProdBraided (revRev T) := hb
    canonicalAlgebra.centralize_fst (RevBraided.toRev (η ⋙ E₁.ι)) E₂.ι hb' fun b =>
      Centralizes.map E₁.ι ((h ▸ η.obj_mem_essImage b : mugerCenter C (η.obj b)) c trivial).symm
  have hA := isCondensable_glue (η ⋙ E₁.ι) E₂.ι T hb
  have := LocalMod.isFusion_of_isNondegenerate ℂ hP hA
  obtain ⟨_, _⟩ := full_and_faithful_freeFunctor_glue η E₁.ι E₂.ι T hd
  have hj : IsMinimalExtension (freeFunctor (E₁.ι ⋙ fstFunctor T) hd) := by
    have h1 := (isMinimalExtension_iff_FPdimCat_eq η h.symm E₁.ι hM).1 E₁.isMinimalExtension
    have h2 := (isMinimalExtension_iff_FPdimCat_eq (𝟭 E) (mugerCenter_eq_essImage_id E) E₂.ι hN).1
      E₂.isMinimalExtension
    have h3 := LocalMod.FPdimCat_mul_FPdim_sq ℂ hP hA
    rw [FPdim_eq_of_isGluingAlgebra (η ⋙ E₁.ι) E₂.ι T hT (isGluingAlgebra_glue _ _ _),
      hT.FPdimCat_eq_mul, h1, h2] at h3
    rw [isMinimalExtension_iff_FPdimCat_eq η h.symm _ (LocalMod.hasTrivialMugerCenter ℂ hP hA)]
    refine mul_right_cancel₀ (pow_ne_zero 2 (FPdimCat_pos ℂ E).ne') (h3.trans ?_)
    ring
  obtain ⟨E₃, e⟩ := hj.exists_minimalExtension_isEquivalentExtension
  exact ⟨E₃, isRelativeProduct_of_isEquivalentExtension_glue s.isBraidedFusionOver E₁.isMinimalExtension
    E₂.isMinimalExtension T hd e.symm⟩

end CatLib.FusionCategory
