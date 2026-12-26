/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Center.PointedBoson
public import CatLib.FusionCategory.ModularExtension.Minimal.CentralizingDimension
public import CatLib.TensorCategory.MugerCenterDim
public import CatLib.TensorCategory.SlightlyDegenerate.Laws
public import CatLib.FusionCategory.ModularExtension.MinimalModular

@[expose] public section
open CatLib
/-!
# The dimension criterion for minimal extensions of slightly degenerate categories

Let `ι : C ⥤ M` be a linear braided full embedding of a slightly degenerate braided fusion
category in a braided fusion category with trivial Müger centre.  Write `D` for the image of `C`
and `Z` for that of its Müger centre, so `dim D = dim C` and `dim Z = 2`.  As
`dim D * dim D' = dim M = dim Z * dim Z'`, `D ≤ Z'` and `Z ≤ D'`, each of `Z' = D` and `D' = Z`
holds exactly when `dim M = 2 * dim C`.

* `CatLib.TensorCategory.globalDim_eq_sum_essImage`: the global dimension of a full subcategory image.
* `CatLib.TensorCategory.isMinimalExtension_iff_of_isSlightlyDegenerate`: the criterion.
-/

universe v₁ v₂ u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [AdmitsFusion ℂ C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [RightRigidCategory M] [AdmitsFusion ℂ M]

open Classical in
/-- The global dimension of a category is the sum of the squared norms of the simple objects of
a category in the image of a monoidal linear full embedding. -/
theorem globalDim_eq_sum_essImage [Fintype (SimpleClass M)] (ι : C ⥤ M) [ι.Monoidal]
    [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] :
    globalDim ℂ C = ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => ι.essImage a.rep),
      squaredNorm ℂ a.rep := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ := AdmitsLocallyFinite.toAbelian ℂ C
  let _ := AdmitsLocallyFinite.toAbelian ℂ M
  have hCfin : ∀ X Y : C, Module.Finite ℂ (X ⟶ Y) := fun X Y => AdmitsLocallyFinite.finite_hom X Y
  have hMfin : ∀ X Y : M, Module.Finite ℂ (X ⟶ Y) := fun X Y => AdmitsLocallyFinite.finite_hom X Y
  have hfr : ∀ X Y : C, Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (ι.obj X ⟶ ι.obj Y) :=
    fun X Y => (LinearEquiv.ofBijective (ι.mapLinearMap ℂ (X := X) (Y := Y))
      ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := M)
  have hs : ∀ X : C, Simple X → Simple (ι.obj X) := fun X _ =>
    simple_of_finrank_end_eq_one ℂ _
      ((hfr X X).symm.trans (finrank_endomorphism_simple_eq_one ℂ X))
  let f : SimpleClass C → SimpleClass M := fun a =>
    haveI := hs a.rep inferInstance
    SimpleClass.of (ι.obj a.rep)
  have hf : ∀ a, Nonempty ((f a).rep ≅ ι.obj a.rep) := fun a =>
    have := hs a.rep inferInstance
    SimpleClass.rep_iso _
  have hinj : Function.Injective f := fun a b h => by
    obtain ⟨i⟩ := hf a
    obtain ⟨j⟩ := hf b
    rw [← SimpleClass.of_rep a, ← SimpleClass.of_rep b]
    exact (SimpleClass.of_eq_iff).2
      ⟨ι.preimageIso (i.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ j)⟩
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  have himage : (Finset.univ.filter fun a : SimpleClass M => ι.essImage a.rep) =
      Finset.univ.image f := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨V, ⟨e⟩⟩
      have hV : Simple V := simple_of_finrank_end_eq_one ℂ V (by
        rw [hfr, (Linear.homCongr ℂ e e).finrank_eq]
        exact finrank_endomorphism_simple_eq_one ℂ w.rep)
      obtain ⟨i⟩ := hf (SimpleClass.of V)
      obtain ⟨t⟩ := SimpleClass.rep_iso V
      refine ⟨SimpleClass.of V, ?_⟩
      rw [← SimpleClass.of_rep (f (SimpleClass.of V)), ← SimpleClass.of_rep w]
      exact (SimpleClass.of_eq_iff).2 ⟨i ≪≫ ι.mapIso t ≪≫ e⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨i⟩ := hf a
      exact ⟨a.rep, ⟨i.symm⟩⟩
  rw [himage, Finset.sum_image hinj.injOn, globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hιa := hs a.rep inferInstance
  obtain ⟨i⟩ := hf a
  rw [squaredNorm_eq_of_iso ℂ i]
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual ℂ a.rep
  let : ExactPairing (a.repᘁ : C) a.rep := exactPairingCongrRight ψ
  let : ExactPairing (ι.obj a.rep) (ι.obj (a.repᘁ : C)) :=
    CatLib.mapExactPairing ι a.rep _
  let : ExactPairing (ι.obj (a.repᘁ : C)) (ι.obj a.rep) :=
    CatLib.mapExactPairing ι _ a.rep
  have h1 : HasScalarEnd ℂ (𝟙_ C) := isSplit_unit ℂ
  obtain ⟨dL, hL⟩ : ∃ d : ℂ,
      Pivotal.leftTrace a.rep (a.repᘁ : C) (𝟙 a.rep) = d • 𝟙 (𝟙_ C) := ⟨_, h1.eq_smul _⟩
  obtain ⟨dR, hR⟩ : ∃ d : ℂ,
      Pivotal.rightTrace a.rep (a.repᘁ : C) (𝟙 a.rep) = d • 𝟙 (𝟙_ C) := ⟨_, h1.eq_smul _⟩
  rw [squaredNorm_eq_mul_of_exactPairing ℂ a.rep (a.repᘁ : C) hL hR,
    squaredNorm_eq_mul_of_exactPairing ℂ (ι.obj a.rep) (ι.obj (a.repᘁ : C))]
  · rw [← ι.map_id, Functor.Monoidal.leftTrace_map, hL, ι.map_smul, ι.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  · rw [← ι.map_id, Functor.Monoidal.rightTrace_map, hR, ι.map_smul, ι.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

variable [BraidedCategory C] [BraidedCategory M]

/-- **The dimension criterion.**  For a linear braided full embedding of a slightly degenerate
braided fusion category in a braided fusion category with trivial Müger centre, being a minimal
extension, having twice the dimension, and the centralizer of the image being the image of the
Müger centre are the same. -/
theorem isMinimalExtension_iff_of_isSlightlyDegenerate (hC : IsSlightlyDegenerate ℂ C)
    (ι : C ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
    (hM : HasTrivialMugerCenter M) :
    (IsMinimalExtension ι ↔ IsMinimalModularExtension ι) ∧
      (IsMinimalExtension ι ↔ braidedCentralizer ι.essImage = (mugerCenter C).map ι) := by
  classical
  have hfin : Finite (SimpleClass M) := SimpleClass.finite_of_admits ℂ M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have : Limits.HasFiniteBiproducts C := AdmitsLocallyFinite.hasFiniteBiproducts ℂ C
  let _ := AdmitsLocallyFinite.toAbelian ℂ C
  let _ := AdmitsLocallyFinite.toAbelian ℂ M
  have := isFusion_mugerCenter ℂ (C := C)
  have : Limits.HasFiniteBiproducts (mugerCenter C).FullSubcategory :=
    AdmitsLocallyFinite.hasFiniteBiproducts ℂ _
  let _ := AdmitsLocallyFinite.toAbelian ℂ (mugerCenter C).FullSubcategory
  have hD : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
  have hmap : (mugerCenter C).map ι = ((mugerCenter C).ι ⋙ ι).essImage := by
    ext Y
    constructor
    · rintro ⟨X, hX, ⟨e⟩⟩
      exact ⟨⟨X, hX⟩, ⟨e⟩⟩
    · rintro ⟨X, ⟨e⟩⟩
      exact ⟨X.obj, X.property, ⟨e⟩⟩
  have hZ : IsThickMonoidal ((mugerCenter C).map ι) := by
    rw [hmap]
    exact isThickMonoidal_essImage _
  obtain ⟨δ, hδm, hδs, -, ⟨tδ⟩, hδ1, hδ⟩ := hC.exists_simple_fermion
  have h1s : Simple (𝟙_ M) := AdmitsTensor.simple_unit ℂ M
  have hMfin : ∀ X Y : M, Module.Finite ℂ (X ⟶ Y) := fun X Y => AdmitsLocallyFinite.finite_hom X Y
  have hCfin : ∀ X Y : C, Module.Finite ℂ (X ⟶ Y) := fun X Y => AdmitsLocallyFinite.finite_hom X Y
  let u : ι.obj δ ⊗ ι.obj δ ≅ 𝟙_ M :=
    Functor.Monoidal.μIso ι δ δ ≪≫ ι.mapIso tδ ≪≫ (Functor.Monoidal.εIso ι).symm
  have hfinv : CatLib.IsTensorInvertible (ι.obj δ) := ⟨_, ⟨u⟩, ⟨u⟩⟩
  have hfs : Simple (ι.obj δ) := CatLib.IsTensorInvertible.simple hfinv
  let one : SimpleClass M := SimpleClass.of (𝟙_ M)
  obtain ⟨e1⟩ : Nonempty (one.rep ≅ 𝟙_ M) := SimpleClass.rep_iso (𝟙_ M)
  let f : SimpleClass M := SimpleClass.of (ι.obj δ)
  obtain ⟨ef⟩ : Nonempty (f.rep ≅ ι.obj δ) := SimpleClass.rep_iso _
  have hne : one ≠ f := fun h => hδ1 ⟨ι.preimageIso
    (ef.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ e1 ≪≫ Functor.Monoidal.εIso ι)⟩
  -- the four sets of simple objects
  let K : Finset (SimpleClass M) := Finset.univ.filter fun a => ι.essImage a.rep
  let K' : Finset (SimpleClass M) := Finset.univ.filter fun a => braidedCentralizer ι.essImage a.rep
  let L : Finset (SimpleClass M) := Finset.univ.filter fun a => (mugerCenter C).map ι a.rep
  let L' : Finset (SimpleClass M) :=
    Finset.univ.filter fun a => braidedCentralizer ((mugerCenter C).map ι) a.rep
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  have hL : L = {one, f} := by
    ext w
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨V, hV, ⟨e⟩⟩
      have hVs : Simple V := simple_of_finrank_end_eq_one ℂ V (by
        rw [(LinearEquiv.ofBijective (ι.mapLinearMap ℂ (X := V) (Y := V))
          ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq, (Linear.homCongr ℂ e e).finrank_eq]
        exact finrank_endomorphism_simple_eq_one ℂ w.rep)
      rcases hδ V hV hVs with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
      · left
        rw [← SimpleClass.of_rep w]
        exact (SimpleClass.of_eq_iff).2
          ⟨e.symm ≪≫ ι.mapIso t ≪≫ (Functor.Monoidal.εIso ι).symm⟩
      · right
        rw [← SimpleClass.of_rep w]
        exact (SimpleClass.of_eq_iff).2 ⟨e.symm ≪≫ ι.mapIso t⟩
    · rintro (rfl | rfl)
      · exact ⟨𝟙_ C, (mugerCenter C).prop_unit,
          ⟨(Functor.Monoidal.εIso ι).symm ≪≫ e1.symm⟩⟩
      · exact ⟨δ, hδm, ⟨ef.symm⟩⟩
  have hLsum : ∑ a ∈ L, squaredNorm ℂ a.rep = 2 := by
    rw [hL, Finset.sum_pair hne,
      squaredNorm_out_eq_one_of_isInvertible ℂ (CatLib.isTensorInvertible_unit.of_iso e1.symm),
      squaredNorm_out_eq_one_of_isInvertible ℂ (hfinv.of_iso ef.symm)]
    norm_num
  have hKK : globalDim ℂ C * ∑ a ∈ K', squaredNorm ℂ a.rep = globalDim ℂ M := by
    rw [globalDim_eq_sum_essImage ι]
    exact sum_squaredNorm_mul_sum_centralizer ℂ hM ι.essImage
  have hLL : 2 * ∑ a ∈ L', squaredNorm ℂ a.rep = globalDim ℂ M := by
    rw [← hLsum]
    exact sum_squaredNorm_mul_sum_centralizer ℂ hM ((mugerCenter C).map ι)
  have hDZ : ι.essImage ≤ braidedCentralizer ((mugerCenter C).map ι) := by
    rintro _ ⟨X, ⟨x⟩⟩ _ ⟨Y, hY, ⟨y⟩⟩
    exact ((Centralizes.map ι ((mugerCenter_iff.1 hY X).symm)).of_iso_left x).of_iso_right y
  have hZD : (mugerCenter C).map ι ≤ braidedCentralizer ι.essImage := by
    rintro _ ⟨Y, hY, ⟨y⟩⟩ _ ⟨X, ⟨x⟩⟩
    exact ((Centralizes.map ι (mugerCenter_iff.1 hY X)).of_iso_left y).of_iso_right x
  have hC0 : globalDim ℂ C ≠ 0 := by
    rw [globalDim_eq_sum_essImage ι]
    exact sum_squaredNorm_ne_zero ℂ _ ⟨one, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ι.essImage.prop_of_iso e1.symm ⟨𝟙_ C, ⟨(Functor.Monoidal.εIso ι).symm⟩⟩⟩⟩
  -- a subcategory contained in a centralizer is it when the dimensions agree
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := M)
  have key : ∀ (D E : ObjectProperty M) [IsThickMonoidal D], D ≤ braidedCentralizer E →
      (braidedCentralizer E = D ↔
        ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => braidedCentralizer E a.rep),
            squaredNorm ℂ a.rep =
          ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => D a.rep), squaredNorm ℂ a.rep) := by
    intro D E _ hle
    have hsub : (Finset.univ.filter fun a : SimpleClass M => D a.rep) ⊆
        Finset.univ.filter fun a : SimpleClass M => braidedCentralizer E a.rep := fun a ha =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle _ (Finset.mem_filter.1 ha).2⟩
    constructor
    · intro h
      rw [h]
    · intro h
      rw [← Finset.sum_sdiff hsub] at h
      refine le_antisymm (fun V hV => ?_) hle
      obtain ⟨Dec⟩ := nonempty_decomposition_out ℂ V
      refine IsThickMonoidal.prop_of_decomposition D Dec fun j => ?_
      by_contra hj
      have hjE : braidedCentralizer E (Dec.idx j).rep :=
        centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hV
      exact sum_squaredNorm_ne_zero ℂ _ ⟨Dec.idx j, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_univ _, hjE⟩,
          fun h' => hj (Finset.mem_filter.1 h').2⟩⟩ (add_eq_right.1 h)
  have hmin : braidedCentralizer ((mugerCenter C).map ι) = ι.essImage ↔
      globalDim ℂ M = 2 * globalDim ℂ C := by
    rw [key ι.essImage _ hDZ, ← hLL, ← globalDim_eq_sum_essImage ι]
    exact ⟨fun h => congrArg _ h, fun h => mul_left_cancel₀ two_ne_zero h⟩
  have hcen : braidedCentralizer ι.essImage = (mugerCenter C).map ι ↔
      globalDim ℂ M = 2 * globalDim ℂ C := by
    rw [key _ _ hZD, hLsum, ← hKK, mul_comm 2 (globalDim ℂ C)]
    exact ⟨fun h => congrArg _ h, fun h => mul_left_cancel₀ hC0 h⟩
  have hiff : IsMinimalExtension ι ↔ braidedCentralizer ((mugerCenter C).map ι) = ι.essImage :=
    ⟨fun h => h.centralizer_map_mugerCenter, fun h => ⟨‹_›, hM, ‹_›, ‹_›, ‹_›, ‹_›, h⟩⟩
  exact ⟨hiff.trans (hmin.trans ⟨fun h => ⟨hC, hM, ‹_›, ‹_›, ‹_›, ‹_›, h⟩,
    fun h => h.globalDim_eq⟩), hiff.trans (hmin.trans hcen.symm)⟩

end CatLib.TensorCategory
