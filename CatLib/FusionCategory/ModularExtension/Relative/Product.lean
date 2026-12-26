/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.ThreeFactors
public import CatLib.FusionCategory.ModularExtension.Minimal.Model
public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalTriple
public import CatLib.FusionCategory.ModularExtension.Relative.Centralizing
public import CatLib.FusionCategory.ModularExtension.Relative.DimensionCriterion
public import CatLib.FusionCategory.ModularExtension.Relative.TripleProduct

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Products and quotients of minimal extensions -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib.TensorCategory CatLib.TensorCategory.LocalMod CatLib.FusionCategory.RelativeProduct StandardForms.GaloisSignature

universe v u₀ u u₁ u₂ u₃ u₄ u₅ u₆

namespace CatLib.TensorCategory

/-- Extensions are equivalent when they are with the reverse braidings. -/
theorem _root_.CatLib.LinearBraidedEquivalence.Over.of_toRev {E : Type u₀} [Category.{v} E] [MonoidalCategory E]
    [SymmetricCategory E] {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N]
    [MonoidalCategory N] [BraidedCategory N] {N' : Type u₂} [Category.{v} N'] [Preadditive N']
    [Linear ℂ N'] [MonoidalCategory N'] [BraidedCategory N'] {κ : E ⥤ N} [κ.Braided] {κ' : E ⥤ N'}
    [κ'.Braided] (h : LinearBraidedEquivalence.Over ℂ (RevBraided.toRev κ) (RevBraided.toRev κ')) :
    LinearBraidedEquivalence.Over ℂ κ κ' := by
  obtain ⟨G, _, h₁, h₂, h₃, t, ht⟩ := LinearBraidedEquivalence.Over.iff_exists_functor.mp h
  exact LinearBraidedEquivalence.Over.iff_exists_functor.mpr
    ⟨RevBraided.map G, (inferInstance : (RevBraided.map G).Braided), h₁, h₂, h₃, t, ht⟩

/-- The dimension of a minimal extension. -/
theorem IsMinimalExtension.FPdimCat_eq {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [BraidedCategory E] [AdmitsFusion ℂ E] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C]
    {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {ι : C ⥤ M} [ι.Braided] {η : E ⥤ C} [η.Braided] [η.Additive] [η.Linear ℂ]
    [η.Full] [η.Faithful] (hι : IsMinimalExtension ι) (hη : mugerCenter C = η.essImage) :
    have := hι.isFusion
    fusionGlobalFPDim (C := M) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ := by
  obtain ⟨_, hM, _, _, _, _, -⟩ := id hι
  exact (isMinimalExtension_iff_FPdimCat_eq η hη ι hM).1 hι

end CatLib.TensorCategory

namespace CatLib.FusionCategory.IsRelativeProduct

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {η : E ⥤ C} [η.Braided] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful]
  {ι : C ⥤ M} [ι.Braided] {κ : E ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l : E ⥤ Z} [l.Braided]

/-- **A relative product has a central triple.** -/
theorem exists_isCentralTriple (h : IsRelativeProduct η (𝟭 E) ι κ j l) :
    ∃ (F : Type (max 1 u₁ u₂ v)) (_ : Category.{v} F) (_ : Preadditive F) (_ : Linear ℂ F)
      (_ : MonoidalCategory F) (_ : MonoidalPreadditive F) (_ : MonoidalLinear ℂ F)
      (_ : AdmitsFusion ℂ F) (a : M ⥤ Center F) (_ : a.Braided) (b : N ⥤ Center F)
      (_ : b.Braided) (z : RevBraided Z ⥤ Center F) (_ : z.Braided),
      IsCentralTriple η ι κ j a b z := by
  obtain ⟨hη, -, hι, hκ, -⟩ := id h
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  have dM := hι.FPdimCat_eq hη.essImage_eq.symm
  have dN := hκ.FPdimCat_eq (mugerCenter_eq_essImage_id E)
  obtain ⟨_, _, _, _, _, _, hι'⟩ := hι
  obtain ⟨_, _, _, _, _, _, hκ'⟩ := hκ
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, T, _, _, _, hd, e⟩ :=
    h.exists_isEquivalentExtension_glue
  have hL := isCondensable_glue (η ⋙ ι) κ T Fact.out
  have hf := ProjMod.isFusion ℂ hL
  obtain ⟨z, _, hz⟩ := (isCentralTriple_glue T hd hL.2.1 (by rw [dM, dN]; ring)).exists_rev e.symm
  exact ⟨_, _, _, _, _, _, _, hf, _, _, _, _, _, _, hz⟩

omit [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] [AdmitsFusion ℂ C] in
omit [SymmetricCategory E] [Preadditive C] [Linear ℂ C] [Preadditive M] [Linear ℂ M]
  [Preadditive N] [Linear ℂ N] [η.Braided] [κ.Braided] in
/-- The free modules on an extension are local over the gluing algebra. -/
theorem centralize_glue (hη : mugerCenter C = η.essImage) [RightRigidCategory E] {P : Type u₄}
    [Category.{v} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]
    [MonoidalPreadditive P] [HasFiniteBiproducts P] {T : M × N ⥤ P} [T.Monoidal]
    (hb : IsProdBraided T) (c : C) :
    Centralizes ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T) :=
  canonicalAlgebra.centralize_fst (RevBraided.toRev (η ⋙ ι)) κ
    (show IsProdBraided (revRev T) from hb) (X := ι.obj c) fun e => Centralizes.map ι
      ((mugerCenter_iff.1 (hη ▸ η.obj_mem_essImage e) c).symm)

/-- **A central triple makes a relative product.** -/
theorem of_isCentralTriple (hη : mugerCenter C = η.essImage) (hι : IsMinimalExtension ι)
    (hκ : IsMinimalExtension κ) (hj : IsMinimalExtension j) {F : Type u₄} [Category.{v} F]
    [Preadditive F] [Linear ℂ F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear ℂ F]
    [AdmitsFusion ℂ F] {a : M ⥤ Center F} [a.Braided] {b : N ⥤ Center F} [b.Braided]
    {z : RevBraided Z ⥤ Center F} [z.Braided] (h : IsCentralTriple η ι κ j a b z) :
    IsRelativeProduct η (𝟭 E) ι κ j (η ⋙ j) := by
  have hη₀ : IsBraidedFusionOver ℂ η := ⟨inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hη.symm⟩
  have hι₀ := hι
  have hκ₀ := hκ
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  have dM := hι.FPdimCat_eq hη
  have dN := hκ.FPdimCat_eq (mugerCenter_eq_essImage_id E)
  have dZ := hj.FPdimCat_eq hη
  have hι' := hι.centralizer_essImage hη
  obtain ⟨_, hM, _, _, _, _, _⟩ := hι
  obtain ⟨_, hN, _, _, _, _, _⟩ := hκ
  have := hj.isFusion
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ := exists_isDeligneProduct hM hN
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := P)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ P
  have := AdmitsMultitensor.hasCoequalizers ℂ P
  have := AdmitsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := AdmitsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : IsMonHom (Iso.refl (glue (η ⋙ ι) κ T)).hom := inferInstanceAs (IsMonHom (𝟙 _))
  exact isRelativeProduct_of_isEquivalentExtension_glue hη₀ hι₀ hκ₀ T (centralize_glue hη hb)
    (h.isEquivalentExtension_glue hM hN hι'.le dM dN dZ T (isCondensable_glue (η ⋙ ι) κ T hb)
      (Iso.refl _) _)

/-- **The relative product is well defined**: equivalent extensions have equivalent products. -/
theorem isEquivalentExtension (h : IsRelativeProduct η (𝟭 E) ι κ j l) {M' : Type u₄}
    [Category.{v} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M'] [BraidedCategory M']
    {ι' : C ⥤ M'} [ι'.Braided] {N' : Type u₅} [Category.{v} N'] [Preadditive N'] [Linear ℂ N']
    [MonoidalCategory N'] [BraidedCategory N'] {κ' : E ⥤ N'} [κ'.Braided] {Z' : Type u₆}
    [Category.{v} Z'] [Preadditive Z'] [Linear ℂ Z'] [MonoidalCategory Z'] [BraidedCategory Z']
    {j' : C ⥤ Z'} [j'.Braided] {l' : E ⥤ Z'} [l'.Braided] (hj' : IsMinimalExtension j')
    (h' : IsRelativeProduct η (𝟭 E) ι' κ' j' l') (eι : LinearBraidedEquivalence.Over ℂ ι ι')
    (eκ : LinearBraidedEquivalence.Over ℂ κ κ') : LinearBraidedEquivalence.Over ℂ j j' := by
  obtain ⟨hη, -, hι, hκ, -⟩ := id h
  replace hη := hη.essImage_eq.symm
  obtain ⟨F, _, _, _, _, _, _, _, _, _, _, _, _, _, t⟩ := h'.exists_isCentralTriple
  obtain ⟨_, _, t⟩ := t.exists_left eι
  obtain ⟨_, _, t⟩ := t.exists_right eκ
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := E)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := E)
  have dM := hι.FPdimCat_eq hη
  have dN := hκ.FPdimCat_eq (mugerCenter_eq_essImage_id E)
  have dZ := hj'.FPdimCat_eq hη
  have hι' := hι.centralizer_essImage hη
  obtain ⟨_, hM, _, _, _, _, _⟩ := hι
  obtain ⟨_, hN, _, _, _, _, _⟩ := hκ
  have := hj'.isFusion
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, T, _, _, _, hd, e⟩ :=
    h.exists_isEquivalentExtension_glue
  have : IsMonHom (Iso.refl (glue (η ⋙ ι) κ T)).hom := inferInstanceAs (IsMonHom (𝟙 _))
  exact e.symm.trans (t.isEquivalentExtension_glue hM hN hι'.le dM dN dZ T
    (isCondensable_glue (η ⋙ ι) κ T Fact.out) (Iso.refl _) hd)

omit [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] in
omit [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [SymmetricCategory E] [AdmitsFusion ℂ E]
  [Preadditive M] [Linear ℂ M] [Preadditive Z] [Linear ℂ Z] [η.Braided] [j.Braided] in
/-- The free modules on the symmetric category are local over the canonical algebra of `C`. -/
theorem centralize_canonicalAlgebra (hη : mugerCenter C = η.essImage) [RightRigidCategory C]
    {P : Type u₄} [Category.{v} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]
    [MonoidalPreadditive P] [HasFiniteBiproducts P] {T : RevBraided Z × M ⥤ P} [T.Monoidal]
    (hb : IsProdBraided T) (e : E) :
    Centralizes (((η ⋙ ι) ⋙ sndFunctor T).obj e) (canonicalAlgebra j ι T) :=
  canonicalAlgebra.centralize_snd j ι hb fun c => Centralizes.map ι
    (mugerCenter_iff.1 (hη ▸ η.obj_mem_essImage e) c)

/-- **Cancellation**: two extensions of the symmetric category with equivalent products with an
extension of `C` are equivalent. -/
theorem isEquivalentExtension_right (h : IsRelativeProduct η (𝟭 E) ι κ j l)
    (hj : IsMinimalExtension j) {M' : Type u₄} [Category.{v} M'] [Preadditive M'] [Linear ℂ M']
    [MonoidalCategory M'] [BraidedCategory M'] {ι' : C ⥤ M'} [ι'.Braided] {N' : Type u₅}
    [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N'] [BraidedCategory N']
    {κ' : E ⥤ N'} [κ'.Braided] {Z' : Type u₆} [Category.{v} Z'] [Preadditive Z'] [Linear ℂ Z']
    [MonoidalCategory Z'] [BraidedCategory Z'] {j' : C ⥤ Z'} [j'.Braided] {l' : E ⥤ Z'}
    [l'.Braided] (h' : IsRelativeProduct η (𝟭 E) ι' κ' j' l') (eι : LinearBraidedEquivalence.Over ℂ ι ι')
    (ej : LinearBraidedEquivalence.Over ℂ j j') : LinearBraidedEquivalence.Over ℂ κ κ' := by
  obtain ⟨hη, -, hι, hκ, -⟩ := id h
  replace hη := hη.essImage_eq.symm
  obtain ⟨-, -, -, hκ', -⟩ := id h'
  obtain ⟨F, _, _, _, _, _, _, _, _, _, _, _, _, _, t⟩ := h.exists_isCentralTriple
  obtain ⟨F', _, _, _, _, _, _, _, _, _, _, _, _, _, t'⟩ := h'.exists_isCentralTriple
  obtain ⟨_, _, t'⟩ := t'.exists_left eι
  obtain ⟨_, _, t'⟩ := t'.exists_rev ej
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have dM := hι.FPdimCat_eq hη
  have dN := hκ.FPdimCat_eq (mugerCenter_eq_essImage_id E)
  have dN' := hκ'.FPdimCat_eq (mugerCenter_eq_essImage_id E)
  have dZ := hj.FPdimCat_eq hη
  have hι' := hι.centralizer_comp_essImage hη
  obtain ⟨_, hM, _, _, _, _, _⟩ := hι
  obtain ⟨_, hZ, _, _, _, _, _⟩ := hj
  have := hκ.isFusion
  have := hκ'.isFusion
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ :=
    exists_isDeligneProduct (RevBraided.hasTrivialMugerCenter_iff.2 hZ) hM
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := P)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ P
  have := AdmitsMultitensor.hasCoequalizers ℂ P
  have := AdmitsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := AdmitsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : IsMonHom (Iso.refl (canonicalAlgebra j ι T)).hom := inferInstanceAs (IsMonHom (𝟙 _))
  have hL := canonicalAlgebra.isCondensable j ι T
  have hd := centralize_canonicalAlgebra (ι := ι) (j := j) hη hb
  have e := t.isEquivalentExtension_canonicalAlgebra hM hZ hι'.le dM dN dZ T hL (Iso.refl _) hd
  have e' := t'.isEquivalentExtension_canonicalAlgebra hM hZ hι'.le dM dN' dZ T hL (Iso.refl _) hd
  exact (e.symm.trans e').of_toRev

/-- **Division**: every extension of `C` is a product of any other one with an extension of the
symmetric category. -/
theorem exists_right (hη : mugerCenter C = η.essImage) (hι : IsMinimalExtension ι)
    (hj : IsMinimalExtension j) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct η (𝟭 E) ι E₂.ι j (η ⋙ j) := by
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have dM := hι.FPdimCat_eq hη
  have dZ := hj.FPdimCat_eq hη
  have hι₀ := hι
  have hj₀ := hj
  obtain ⟨_, hM, _, _, _, _, _⟩ := hι
  obtain ⟨_, hZ, _, _, _, _, _⟩ := hj
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ :=
    exists_isDeligneProduct (RevBraided.hasTrivialMugerCenter_iff.2 hZ) hM
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := P)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ P
  have := AdmitsMultitensor.hasCoequalizers ℂ P
  have := AdmitsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := AdmitsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have hL := canonicalAlgebra.isCondensable j ι T
  have hd := centralize_canonicalAlgebra (ι := ι) (j := j) hη hb
  have hf := ProjMod.isFusion ℂ hL
  have t := isCentralTriple_canonicalAlgebra T hd hL.2.1 (by rw [dM, dZ]; ring)
  have hκ : IsMinimalExtension (RevBraided.toRev (freeFunctor ((η ⋙ ι) ⋙ sndFunctor T) hd)) := by
    let _ : RigidCategory P := AdmitsMultitensor.rigidCategory ℂ P
    have hF : AdmitsFusion ℂ (LocalMod (canonicalAlgebra j ι T)) :=
      LocalMod.isFusion_of_isNondegenerate ℂ hP hL
    have := hT.additive_sndFunctor
    have := hT.linear_sndFunctor
    obtain ⟨s, -⟩ := t.monoidallyIso_right
    obtain ⟨_, _, _, _⟩ := t.isCentralEmbedding_left
    obtain ⟨_, _, _, _⟩ := t.isCentralEmbedding_right
    have h₁ := Functor.Full.of_iso s
    have h₂ := Functor.Faithful.of_iso s
    let G := RevBraided.toRev (freeFunctor ((η ⋙ ι) ⋙ sndFunctor T) hd)
    have : G.Full := Functor.Full.of_comp_faithful G (revLift hL.2.1 ⋙ Center.forget _)
    have : G.Faithful := Functor.Faithful.of_comp G (revLift hL.2.1 ⋙ Center.forget _)
    refine (isMinimalExtension_iff_FPdimCat_eq (𝟭 E) (mugerCenter_eq_essImage_id E) G
      (RevBraided.hasTrivialMugerCenter_iff.2 (LocalMod.hasTrivialMugerCenter ℂ hP hL))).2 ?_
    change fusionGlobalFPDim (C := LocalMod (canonicalAlgebra j ι T)) ℂ = _
    have h₃ := LocalMod.FPdimCat_mul_FPdim_sq ℂ hP hL
    have h₄ : 0 < fusionGlobalFPDim (C := C) ℂ := FPdimCat_pos ℂ C
    have h₅ : fusionGlobalFPDim (C := RevBraided Z) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ := dZ
    rw [canonicalAlgebra.FPdim_eq, hT.FPdimCat_eq_mul, h₅, dM] at h₃
    exact mul_right_cancel₀ (pow_pos h₄ 2).ne' (h₃.trans (by ring))
  obtain ⟨E₂, e⟩ := hκ.exists_minimalExtension_isEquivalentExtension
  obtain ⟨_, _, t⟩ := t.exists_right e
  exact ⟨E₂, of_isCentralTriple hη hι₀ E₂.isMinimalExtension hj₀ t⟩

end CatLib.FusionCategory.IsRelativeProduct
