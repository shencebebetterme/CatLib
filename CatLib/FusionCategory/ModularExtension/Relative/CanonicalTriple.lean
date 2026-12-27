/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalFrame
public import CatLib.FusionCategory.ModularExtension.Relative.Recognition
public import CatLib.FusionCategory.ModularExtension.Relative.RevLift
public import CatLib.FusionCategory.ModularExtension.Relative.Triple

@[expose] public section
open CatLib
/-!
# Central triples from canonical algebras

Two extensions determine a central triple, in which the third one is a category of local modules.

* `CatLib.TensorCategory.isCentralTriple_glue`: for extensions `M` of `C` and `N` of `E`, the local modules over
  the gluing algebra of `E` in the Deligne product of `M` and `N` are the third extension.
* `CatLib.TensorCategory.isCentralTriple_canonicalAlgebra`: for extensions `M` and `Z` of `C`, the local modules
  over the canonical algebra of `C` in the Deligne product of `Z`, with the reverse braiding, and
  `M` are, with the reverse braiding, the second extension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₀ v₁ v u₀ u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

open LocalModules CatLib.FusionCategory.RelativeProduct

variable {E : Type u₀} [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [AdmitsFusion ℂ P] [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full]

omit [AdmitsFusion ℂ C] in
/-- **The central triple of the gluing algebra**, whose third extension are the local modules. -/
theorem isCentralTriple_glue [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
    [η.Additive] [η.Linear ℂ] [η.Full] {κ : E ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full]
    (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
    (hd : ∀ c, Centralizes ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T))
    (hL : IsSeparableAlgebraObject (glue (η ⋙ ι) κ T)) [AdmitsFusion ℂ (ProjMod (glue (η ⋙ ι) κ T))]
    (hdim : fusionGlobalFPDim (C := M) ℂ * fusionGlobalFPDim (C := N) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ ^ 3) :
    IsCentralTriple η ι κ (freeOn (ι ⋙ fstFunctor T) _ hd)
      (fstFunctor T ⋙ ProjMod.central (glue (η ⋙ ι) κ T))
      (sndFunctor T ⋙ ProjMod.central (glue (η ⋙ ι) κ T)) (revLift hL) where
  isCentralEmbedding_left :=
    canonicalAlgebra.isCentralEmbedding_fst (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
  isCentralEmbedding_right :=
    canonicalAlgebra.isCentralEmbedding_snd (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
  isCentralEmbedding_rev := revLift_embedding hL
  centralize_left_right :=
    canonicalAlgebra.centralize_fst_snd (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
  centralize_left_rev _ _ := centralize_revLift hL _ _
  centralize_right_rev _ _ := centralize_revLift hL _ _
  monoidallyIso_rev := by
    refine MonoidallyIso.trans ?_ (freeOn_revLift (ι ⋙ fstFunctor T) hd hL)
    exact ((MonoidallyIso.assoc _ _ _).comp_left ι).trans (MonoidallyIso.assoc _ _ _).symm
  monoidallyIso_right :=
    (MonoidallyIso.assoc η ι _).symm.trans
      (canonicalAlgebra.monoidallyIso_fst_snd (RevBraided.toRev (η ⋙ ι)) κ (revRev T))
  FPdimCat_eq := by
    have h₁ := ProjMod.FPdimCat_mul_FPdim ℂ (A := glue (η ⋙ ι) κ T)
    have h₂ : FPdim (glue (η ⋙ ι) κ T) = fusionGlobalFPDim (C := E) ℂ :=
      canonicalAlgebra.FPdim_eq (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
    have h₃ : 0 < fusionGlobalFPDim (C := E) ℂ := FPdimCat_pos ℂ E
    rw [h₂, hT.out.FPdimCat_eq_mul, hdim] at h₁
    exact mul_right_cancel₀ h₃.ne' (h₁.trans (by ring))

omit [AdmitsFusion ℂ E] in
/-- **The central triple of two extensions**, whose second extension are the local modules over the
canonical algebra of `C`, with the reverse braiding. -/
theorem isCentralTriple_canonicalAlgebra [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RightRigidCategory C] {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z]
    [MonoidalCategory Z] [BraidedCategory Z] [AdmitsFusion ℂ Z] {j : C ⥤ Z} [j.Braided] [j.Additive]
    [j.Linear ℂ] [j.Full] (T : RevBraided Z × M ⥤ P) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
    (hd : ∀ c, Centralizes (((η ⋙ ι) ⋙ sndFunctor T).obj c) (canonicalAlgebra j ι T))
    (hL : IsSeparableAlgebraObject (canonicalAlgebra j ι T))
    [AdmitsFusion ℂ (ProjMod (canonicalAlgebra j ι T))]
    (hdim : fusionGlobalFPDim (C := Z) ℂ * fusionGlobalFPDim (C := M) ℂ = fusionGlobalFPDim (C := C) ℂ ^ 2 * fusionGlobalFPDim (C := E) ℂ ^ 2) :
    IsCentralTriple η ι (RevBraided.toRev (freeOn ((η ⋙ ι) ⋙ sndFunctor T) _ hd)) j
      (sndFunctor T ⋙ ProjMod.central (canonicalAlgebra j ι T)) (revLift hL)
      (fstFunctor T ⋙ ProjMod.central (canonicalAlgebra j ι T)) where
  isCentralEmbedding_left := canonicalAlgebra.isCentralEmbedding_snd j ι T
  isCentralEmbedding_right := revLift_embedding hL
  isCentralEmbedding_rev := canonicalAlgebra.isCentralEmbedding_fst j ι T
  centralize_left_right _ _ := centralize_revLift hL _ _
  centralize_left_rev _ _ := (canonicalAlgebra.centralize_fst_snd j ι T _ _).symm
  centralize_right_rev _ _ := (centralize_revLift hL _ _).symm
  monoidallyIso_rev := (canonicalAlgebra.monoidallyIso_fst_snd j ι T).symm
  monoidallyIso_right := by
    refine MonoidallyIso.trans ?_ (freeOn_revLift ((η ⋙ ι) ⋙ sndFunctor T) hd hL)
    exact (MonoidallyIso.assoc η ι _).symm.trans
      (((MonoidallyIso.assoc _ _ _).comp_left (η ⋙ ι)).trans (MonoidallyIso.assoc _ _ _).symm)
  FPdimCat_eq := by
    have h₁ := ProjMod.FPdimCat_mul_FPdim ℂ (A := canonicalAlgebra j ι T)
    have h₃ : 0 < fusionGlobalFPDim (C := C) ℂ := FPdimCat_pos ℂ C
    rw [canonicalAlgebra.FPdim_eq, hT.out.FPdimCat_eq_mul] at h₁
    exact mul_right_cancel₀ h₃.ne' ((h₁.trans hdim).trans (by ring))

end CatLib.TensorCategory
