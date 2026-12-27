/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.TensorCategory.CentralizerFunctor
/-
The factorization of the centre of the retracts of free modules over a connected étale algebra.
-/
public import CatLib.TensorCategory.DoubleCentralizerBraided
public import CatLib.TensorCategory.FreeModule.CentralFull
public import CatLib.TensorCategory.LocalBridge.Equivalence

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # The centre of the modules over a connected étale algebra, without a twist -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ u u₁

namespace CatLib.TensorCategory

/-- A linear braided full embedding of a braided fusion category has a fusion subcategory as
essential image, braided equivalent to its source. -/
theorem exists_isBraidedEquivalent_essImage (k : Type w) [Field k]
    {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [AdmitsFusion k B]
    {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E]
    (α : B ⥤ E) [α.Braided] [α.Additive] [α.Linear k] [α.Full] [α.Faithful] :
    ∃ _ : IsThickMonoidal α.essImage, ∃ (I : B ⥤ α.essImage.FullSubcategory) (_ : I.Braided)
      (_ : I.Additive) (_ : I.Linear k), I.IsEquivalence ∧
        I ⋙ α.essImage.ι = α := by
  have hbi : HasBinaryBiproducts B := by
    have := AdmitsLocallyFinite.hasFiniteBiproducts k B
    exact hasBinaryBiproducts_of_finite_biproducts B
  have hic : IsIdempotentComplete B :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hK : IsThickMonoidal α.essImage := isThickMonoidal_essImage α
  refine ⟨hK, ?_⟩
  let I₀ : B ⥤ α.essImage.FullSubcategory := α.essImage.lift α α.obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal α.essImage α _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := α) X Y }
  have : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨α.essImage.isoMk W.property.getIso⟩⟩⟩
  exact ⟨I₀, hI₀b, SubcategoryLift.additive α.essImage α _,
    SubcategoryLift.linear α.essImage α _, { }, rfl⟩

/-- **A non-degenerate fusion subcategory splits off its centralizer**, from the lemmas on
loops: the tensor product exhibits the category as the Deligne product of the subcategory and its
centralizer, and the category is non-degenerate exactly when the centralizer is. -/
theorem isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    {k : Type w} [Field k] [IsAlgClosed k] {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] [AdmitsFusion k E] (K : ObjectProperty E)
    [IsThickMonoidal K] (hK : IsNondegenerate k K.FullSubcategory) :
    IsDeligneProduct k ((K.ι.prod (braidedCentralizer K).ι) ⋙ tensor E) ∧
      (IsNondegenerate k E ↔ IsNondegenerate k (braidedCentralizer K).FullSubcategory) := by
  classical
  have hsplit : ∀ X : E, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k
  have hfin : Finite (SimpleClass E) := SimpleClass.finite_of_admits k E
  let _ : Fintype (SimpleClass E) := Fintype.ofFinite _
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := E)
  have hsimple1 : Simple (𝟙_ E) := simple_unit_of_isSemisimple k
  let _ : RigidCategory E := AdmitsMultitensor.rigidCategory k E
  let X' : SimpleClass E → E := fun a => (a.rep)ᘁ
  let _ : ∀ a : SimpleClass E, ExactPairing (X' a) a.rep := fun a =>
    Pivotal.twistedSwap a.rep (a.rep)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass E =>
    hsplit v.rep inferInstance (Pivotal.encircle i.rep (X' i) v.rep)
  choose dR hdR using fun i : SimpleClass E =>
    hsplit (𝟙_ E) hsimple1 (Pivotal.rightTrace i.rep (X' i) (𝟙 i.rep))
  let Kf : Finset (SimpleClass E) := Finset.univ.filter fun a => K a.rep
  have hKf : ∀ a, a ∈ Kf ↔ K a.rep := fun a => by simp [Kf]
  obtain ⟨hT, φ, hφ⟩ := isDeligneProduct_tensor_centralizer_of_encircle k hsplit K Kf hKf X' m
    hm dR hdR ((isNondegenerate_fullSubcategory_iff_isUnit_det k K X' m hm dR hdR Kf hKf).mp hK)
  exact ⟨hT, isNondegenerate_iff_isNondegenerate_centralizer k K hK φ hφ⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [AdmitsFusion k C]
  {A : C} [MonObj A] [IsCommMonObj A]

namespace ProjMod

/-- The Drinfeld centre of the category of modules over a condensable algebra of a braided fusion
category is a fusion category with trivial Müger centre. -/
theorem isFusion_drinfeldCenter (hA : IsConnectedEtaleAlgebraObject k A) :
    AdmitsFusion k (Center (ProjMod A)) ∧
      HasTrivialMugerCenter (Center (ProjMod A)) := by
  let _ : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  have hP : AdmitsFusion k (ProjMod A) := isFusion k hA
  exact ⟨Center.isFusion_of_isFusion_of_charZero k,
    Center.hasTrivialMugerCenter_of_isFusion k hP⟩

/-- **The centre of the modules over a connected étale algebra factorizes.** For a condensable
algebra `A` of a braided fusion category `C` with trivial Müger centre the functor
`(X, Y) ↦ central X ⊗ Y`, on the product of `C` and the centralizer `K'` of the image of the
central functor, exhibits the Drinfeld centre of `ProjMod A` as their Deligne product, and `K'`
is a fusion category with trivial Müger centre. -/
theorem factorization_central (hM : HasTrivialMugerCenter C) (hA : IsConnectedEtaleAlgebraObject k A) :
    IsDeligneProduct k (((central A).prod (braidedCentralizer (central A).essImage).ι) ⋙
        tensor (Center (ProjMod A))) ∧
      AdmitsFusion k (braidedCentralizer (central A).essImage).FullSubcategory ∧
      HasTrivialMugerCenter (braidedCentralizer (central A).essImage).FullSubcategory := by
  obtain ⟨hZ, hZM⟩ := isFusion_drinfeldCenter k hA
  have := central_full hM hA.2
  have := central_faithful_of_finrank_eq_one hA.2
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := Center (ProjMod A))
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, -⟩ := exists_isBraidedEquivalent_essImage k (central A)
  have hKF : AdmitsFusion k (central A).essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (central A).essImage
  have hKM : HasTrivialMugerCenter (central A).essImage.FullSubcategory := by
    have h : IsBraidedEquivalent k C (central A).essImage.FullSubcategory :=
      ⟨I, hIb, IsFaithfulExactLinear.of_isEquivalence I, hIe⟩
    exact (IsBraidedEquivalent.hasTrivialMugerCenter_iff h).mp hM
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    (central A).essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hKM)
  have hK'F : AdmitsFusion k (braidedCentralizer (central A).essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  refine ⟨?_, hK'F, (isNondegenerate_iff_hasTrivialMugerCenter k).mp
    (hiff.mp ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hZM))⟩
  let I₀ : C ⥤ (central A).essImage.FullSubcategory :=
    (central A).essImage.lift (central A) (central A).obj_mem_essImage
  have hI₀a : I₀.Additive := SubcategoryLift.additive _ (central A) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear _ (central A) _
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨(central A).essImage.isoMk W.property.getIso⟩⟩⟩
  exact hT.prod_comp k I₀ (𝟭 _)

end ProjMod

end CatLib.TensorCategory

namespace CatLib.LocalModules
open CatLib.TensorCategory
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [AdmitsFusion k C]
  {A : C} [MonObj A] [IsCommMonObj A]

set_option backward.isDefEq.respectTransparency false

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [CharZero k] in
/-- Local modules over a connected étale algebra admit a fusion structure. -/
theorem admitsFusion (hA : IsConnectedEtaleAlgebraObject k A) :
    AdmitsFusion k (LocalModules A) := by
  let _ := AdmitsMultitensor.rigidCategory k C
  let _ := AdmitsFusion.withDuals k C
  let _ := braidedFusion k A hA
  let _ := (braidedFusion k A hA).rigid
  let _ := (braidedFusion k A hA).monoidalPreadditive
  exact AdmitsFusion.ofExisting k _

omit [MonoidalLinear k C] in
/-- Triviality of the Müger center is preserved by local condensation. -/
theorem hasTrivialMugerCenter (hM : HasTrivialMugerCenter C)
    (hA : IsConnectedEtaleAlgebraObject k A) : HasTrivialMugerCenter (LocalModules A) := by
  let _ := AdmitsMultitensor.rigidCategory k C
  let _ := AdmitsFusion.withDuals k C
  let _ := braidedFusion k A hA
  let _ := (braidedFusion k A hA).rigid
  let _ := (braidedFusion k A hA).monoidalPreadditive
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := Abelian.hasFiniteBiproducts (C := LocalModules A)
  exact hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr
    (nondegenerate k A hA (hasTrivialMugerCenter_iff_isMugerNondegenerate.mp hM))

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- **The centre of the modules is the product of the category and the local modules.** For a
condensable algebra `A` of a braided fusion category `C` with trivial Müger centre, the functor
`(X, M) ↦ central X ⊗ centerLift M` exhibits the Drinfeld centre of `ProjMod A` as the Deligne
product of `C` and the category of local modules. -/
theorem isDeligneProduct_central_prod_centerLift (hM : HasTrivialMugerCenter C)
    (hA : IsConnectedEtaleAlgebraObject k A) :
    IsDeligneProduct k (((ProjMod.central A).prod (centerLift hA.1.2)) ⋙
      MonoidalCategory.tensor (Center (ProjMod A))) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨hT, -, -⟩ := ProjMod.factorization_central k hM hA
  let L : LocalModules A ⥤ (braidedCentralizer (ProjMod.central A).essImage).FullSubcategory :=
    (braidedCentralizer (ProjMod.central A).essImage).lift (centerLift hA.1.2)
      (centralizer_centerLift hA.1.2)
  have : L.Additive := toCentralizer_additive hA.1.2
  have : L.Linear k := toCentralizer_linear k hA.1.2
  have : L.EssSurj := toCentralizer_essSurj hA.1.2
  have : L.Full := toCentralizer_full hA.1.2
  have : L.Faithful := toCentralizer_faithful hA.1.2
  exact hT.prod_comp k (𝟭 C) L

end CatLib.LocalModules
