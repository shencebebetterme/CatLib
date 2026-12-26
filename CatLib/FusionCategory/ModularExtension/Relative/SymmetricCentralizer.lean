/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.EmergentFermions.Deligne.TransparentAlgebra
public import CatLib.TensorCategory.CentralizeSum
public import CatLib.TensorCategory.LocalModule.BosonFusion
public import CatLib.TensorCategory.SymmetricAnisotropic
public import CatLib.FusionCategory.Witt.CondensationStep
public import CatLib.FusionCategory.Witt.FermionHalf
public import CatLib.FusionCategory.Witt.LocalDimension

@[expose] public section
open CatLib
/-!
# The dimension of the centralizer of a symmetric subcategory

Let `P` be a symmetric fusion subcategory of a non-degenerate braided fusion category `M`. The
dimension of `M` is that of `P` times that of its centralizer:
`CatLib.TensorCategory.FPdimCat_mul_FPdimCat_centralizer`.

Let `A` be a largest connected étale algebra in `P`. The free local `A`-modules on `P` are a
symmetric category without connected étale algebras, so it has at most two simple objects, and its
centralizer is that of the free local modules on the centralizer of `P`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

universe w v v₁ u u₁

namespace CatLib.TensorCategory

/-- If an object `A` represents the maps from `F X` to the unit object up to dimension, the
dimension of the source of `F` is the dimension of `A` times that of the fusion subcategory of the
retracts of the values of `F`. -/
theorem FPdimCat_eq_mul_FPdim_of_retract (k : Type w) [Field k] [IsAlgClosed k] {B : Type u₁}
    [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [AdmitsFusion k B]
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [AdmitsFusion k Q]
    (F : B ⥤ Q) [F.Monoidal] [F.Additive] [F.Linear k] (A : B)
    (hA : ∀ X, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ Q)) (K : ObjectProperty Q)
    [IsThickMonoidal K] [AdmitsFusion k K.FullSubcategory] (hK : ∀ X, K (F.obj X))
    (hF : ∀ Y, K Y → ∃ X, Nonempty (Retract Y (F.obj X))) :
    fusionGlobalFPDim (C := B) k = fusionGlobalFPDim (C := K.FullSubcategory) k * FPdim A := by
  let _ : (K.lift F hK).Monoidal := SubcategoryLift.monoidal K F hK
  have : (K.lift F hK).Additive := SubcategoryLift.additive K F hK
  have : (K.lift F hK).Linear k := SubcategoryLift.linear K F hK
  refine FPdimCat_eq_mul_FPdim_of_surjective k (K.lift F hK) A (fun X => ?_) fun Y _ => ?_
  · rw [hA]
    exact (finrank_hom_fullSubcategory k K ((K.lift F hK).obj X) (𝟙_ _)).symm
  · obtain ⟨X, ⟨r⟩⟩ := hF Y.obj Y.property
    refine ⟨X, ObjectProperty.homMk r.r, fun h => id_nonzero Y (ObjectProperty.hom_ext _ ?_)⟩
    have h1 : r.r = 0 := congrArg InducedCategory.Hom.hom h
    exact r.retract.symm.trans (h1 ▸ comp_zero)

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An object that centralizes the algebra centralizes the local modules that are centralized by the
free module on it. -/
theorem centralize_of_centralize_free {A : C} [MonObj A] [IsCommMonObj A] {V : C}
    (hV : Centralizes V A) (N : LocalMod A) (h : Centralizes (free A V hV) N) :
    Centralizes V N.X := by
  rw [centralize_iff]
  have hi := isIso_freeGen_whiskerRight_tensorπ V hV N
  refine (cancel_mono (freeGen V hV ▷ N.X ≫ tensorπ (free A V hV) N)).1 ?_
  have h1 : tensorπ (free A V hV) N ≫ (β_ (free A V hV) N).hom.1 =
      (β_ (free A V hV).X N.X).hom ≫ tensorπ N (free A V hV) := tensorπ_braiding _ _
  have h2 : tensorπ N (free A V hV) ≫ (β_ N (free A V hV)).hom.1 =
      (β_ N.X (free A V hV).X).hom ≫ tensorπ (free A V hV) N := tensorπ_braiding _ _
  have h3 : (β_ (free A V hV) N).hom.1 ≫ (β_ N (free A V hV)).hom.1 = 𝟙 _ :=
    congrArg Subtype.val h
  rw [Category.id_comp, Category.assoc, ← reassoc_of% braiding_comp_naturality_left, ← h2,
    ← reassoc_of% h1, h3]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] (G : D ⥤ C)
  [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

/-- The maps from a free module to the unit object, if the algebra is a value of a full
embedding. -/
theorem finrank_hom_freeFunctor {A : C} [MonObj A] [IsCommMonObj A]
    (h : ∀ d, Centralizes (G.obj d) A) {B : D} (i : G.obj B ≅ A) (X : D) :
    Module.finrank k (X ⟶ B) =
      Module.finrank k ((freeFunctor G h).obj X ⟶ 𝟙_ (LocalMod A)) := by
  let l : ((freeFunctor G h).obj X ⟶ 𝟙_ (LocalMod A)) ≃ₗ[k] (G.obj X ⟶ A) :=
    { toFun := fun g => freeFunctorGen G h X ≫ g.1
      invFun := fun g => freeFunctorDesc G h (𝟙_ (LocalMod A)) g
      map_add' := fun g g' => Preadditive.comp_add ..
      map_smul' := fun r g => Linear.comp_smul ..
      left_inv := fun g => freeFunctor_hom_ext _ _ (freeFunctorGen_desc _ _ _ _)
      right_inv := fun g => freeFunctorGen_desc G h (𝟙_ (LocalMod A)) g }
  let m : (X ⟶ B) →ₗ[k] (G.obj X ⟶ G.obj B) := G.mapLinearMap k
  exact ((LinearEquiv.ofBijective m ⟨fun _ _ h => G.map_injective h, G.map_surjective⟩).trans
    ((Linear.homCongr k (Iso.refl _) i).trans l.symm)).finrank_eq

end LocalMod

/-- An object centralizes a fusion subcategory if it centralizes its simple objects. -/
theorem centralizer_of_forall_simple (k : Type w) [Field k] {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalCategory N] [BraidedCategory N] [AdmitsFusion k N]
    (K : ObjectProperty N) [IsThickMonoidal K] [AdmitsFusion k K.FullSubcategory] {X : N}
    (h : ∀ Y : K.FullSubcategory, Simple Y → Centralizes X Y.obj) : braidedCentralizer K X := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := N)
  intro Y hY
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := K.FullSubcategory)
  obtain ⟨m, a, i, p, hp⟩ := exists_simpleClass_decomposition k (⟨Y, hY⟩ : K.FullSubcategory)
  refine (Centralizes.of_sum_comp_eq_id (fun j => (p j).hom) (fun j => (i j).hom) ?_
    fun j => (h (a j).rep inferInstance).symm).symm
  exact (K.ι.map_sum _ _).symm.trans (congrArg K.ι.map hp)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- Let `F` be a braided functor whose source is larger by a factor that no transparent connected
étale algebra of the source exceeds. Then the unit object is the only transparent connected étale
algebra of the target. -/
theorem nonempty_iso_unit_of_transparent {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] [AdmitsFusion k E] {S : Type u}
    [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S] [BraidedCategory S]
    [AdmitsFusion k S] (F : E ⥤ S) [F.Braided] [F.Additive] [F.Linear k] {A : E}
    (hA : ∀ (A' : E) [MonObj A'], IsCondensable k A' → (∀ Y, Centralizes A' Y) → FPdim A' ≤ FPdim A)
    (hd : fusionGlobalFPDim (C := E) k = fusionGlobalFPDim (C := S) k * FPdim A) (B : S) [MonObj B] (hB : IsCondensable k B)
    (h : ∀ Y, Centralizes Y B) : Nonempty (B ≅ 𝟙_ S) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := S)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := S)
  have := AdmitsMultitensor.hasCoequalizers k S
  have : ∀ X : S, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    AdmitsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : S, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    AdmitsMultitensor.preservesColimits_tensorRight k
  have : IsCommMonObj B := hB.1
  have : AdmitsFusion k (LocalMod B) := LocalMod.isFusion_of_isCondensable k B hB fun N => h N.X
  let L : S ⥤ LocalMod B := LocalMod.freeFunctor (𝟭 S) h
  have h1 := FPdimCat_eq_mul_FPdim_of_surjective k L B
    (LocalMod.finrank_hom_freeFunctor k (𝟭 S) h (Iso.refl B)) fun N _ => by
      obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hB.2.1 N (h N.X)
      exact ⟨N.X, r, fun h0 => id_nonzero N (hir.symm.trans (h0 ▸ comp_zero))⟩
  have h2 := CatLib.HigherCategory.EmergentFermions.le_FPdimCat_of_transparent k hA hd (F ⋙ L)
  have h3 := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k (LocalMod B))
  rw [h1] at h2
  exact ⟨(exists_isMonHom_iso_unit_of_FPdim_lt_two k hB.2.2 (by nlinarith)).choose⟩

/-- The dimension of the centralizer of a completely anisotropic symmetric subcategory. -/
theorem FPdimCat_mul_FPdimCat_centralizer_of_anisotropic {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalCategory N] [BraidedCategory N] [AdmitsFusion k N]
    (hN : HasTrivialMugerCenter N) (K : ObjectProperty N) [IsThickMonoidal K]
    [AdmitsFusion k K.FullSubcategory] [AdmitsFusion k (braidedCentralizer K).FullSubcategory]
    (hK : K ≤ braidedCentralizer K)
    (hA : ∀ (B : K.FullSubcategory) [MonObj B], IsCondensable k B → Nonempty (B ≅ 𝟙_ _)) :
    fusionGlobalFPDim (C := K.FullSubcategory) k * fusionGlobalFPDim (C := (braidedCentralizer K).FullSubcategory) k = fusionGlobalFPDim (C := N) k := by
  classical
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := N)
  have hsym : ∀ X Y : K.FullSubcategory, Centralizes X Y := fun X Y =>
    Centralizes.of_map K.ι (hK X.obj X.property Y.obj Y.property)
  have hfin : Finite (SimpleClass K.FullSubcategory) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass K.FullSubcategory) := Fintype.ofFinite _
  have h1 : fusionGlobalFPDim (C := K.FullSubcategory) k = Fintype.card (SimpleClass K.FullSubcategory) := by
    rw [fusionGlobalFPDim_eq_sum, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fusionFPDim, (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k a.rep).1
      (isInvertible_of_symmetric_of_anisotropic k hsym hA a.rep), one_pow, Nat.cast_one]
  have : Simple (𝟙_ K.FullSubcategory) := AdmitsTensor.simple_unit k _
  by_cases h : ∀ X : K.FullSubcategory, Simple X → Nonempty (X ≅ 𝟙_ _)
  · have h2 : Fintype.card (SimpleClass K.FullSubcategory) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨SimpleClass.of (𝟙_ K.FullSubcategory), fun a => by
        rw [← SimpleClass.of_rep a, SimpleClass.of_eq_iff]
        exact h a.rep inferInstance⟩
    have hfin : Finite (SimpleClass N) := SimpleClass.finite_of_admits k _
    let _ : Fintype (SimpleClass N) := Fintype.ofFinite _
    rw [h1, h2, Nat.cast_one, one_mul, FPdimCat_fullSubcategory, fusionGlobalFPDim_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ite_eq_left (centralizer_of_forall_simple k K fun Y hY => ?_)
    exact (Centralizes.unit_right a.rep).of_iso_right (K.ι.mapIso (h Y hY).some).symm
  · push Not at h
    obtain ⟨g, hg, hg1⟩ := h
    have hgY (Y : K.FullSubcategory) (_ : Simple Y) : Nonempty (Y ≅ 𝟙_ _) ∨ Nonempty (Y ≅ g) :=
      or_iff_not_imp_left.2 fun h' =>
        nonempty_iso_of_symmetric_of_anisotropic k hsym hA Y g h' (not_nonempty_iff.2 hg1)
    have h2 : Fintype.card (SimpleClass K.FullSubcategory) = 2 := by
      rw [← Finset.card_univ, ← Finset.card_pair (a := SimpleClass.of (𝟙_ K.FullSubcategory))
        (b := SimpleClass.of g) fun h' => hg1.false ((SimpleClass.of_eq_iff).1 h').some.symm]
      congr 1
      ext a
      rw [← SimpleClass.of_rep a]
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        SimpleClass.of_eq_iff]
      exact hgY a.rep inferInstance
    obtain ⟨g', ⟨e⟩, ⟨e'⟩⟩ := (isInvertible_of_symmetric_of_anisotropic k hsym hA g)
    have : Simple g' := CatLib.IsTensorInvertible.simple (⟨_, ⟨e'⟩, ⟨e⟩⟩)
    obtain ⟨i⟩ : Nonempty (g' ≅ g) := (hgY g' inferInstance).resolve_left fun ⟨i⟩ =>
      hg1.false ((ρ_ g).symm ≪≫ whiskerLeftIso g i.symm ≪≫ e)
    rw [h1, h2, FPdimCat_eq_two_mul_of_centralizes k hN (g := g.obj)
      (K.ι.mapIso (whiskerLeftIso g i.symm ≪≫ e)) ⟨fun i => hg1.false (K.isoMk i)⟩ (braidedCentralizer K)
        fun X _ => ?_]
    · norm_cast
    · refine ⟨fun hX => hX g.obj g.property, fun hX => ?_⟩
      refine centralizer_of_forall_simple k K fun Y hY => ?_
      obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := hgY Y hY
      · exact (Centralizes.unit_right X).of_iso_right (K.ι.mapIso i).symm
      · exact hX.of_iso_right (K.ι.mapIso i).symm

/-- **The dimension of the centralizer of a symmetric subcategory.** -/
theorem FPdimCat_mul_FPdimCat_centralizer {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalCategory M] [BraidedCategory M] [AdmitsFusion k M]
    (hM : HasTrivialMugerCenter M) (P : ObjectProperty M) [IsThickMonoidal P]
    [AdmitsFusion k P.FullSubcategory] [AdmitsFusion k (braidedCentralizer P).FullSubcategory]
    (hP : P ≤ braidedCentralizer P) :
    fusionGlobalFPDim (C := P.FullSubcategory) k * fusionGlobalFPDim (C := (braidedCentralizer P).FullSubcategory) k = fusionGlobalFPDim (C := M) k := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  have := AdmitsMultitensor.hasCoequalizers k M
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    AdmitsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    AdmitsMultitensor.preservesColimits_tensorRight k
  have := AdmitsLocallyFinite.hasFiniteBiproducts k P.FullSubcategory
  have : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨T, _, hT, -, hmax⟩ :=
    CatLib.HigherCategory.EmergentFermions.exists_isCondensable_transparent k (B := P.FullSubcategory)
  let A : M := P.ι.obj T
  have hA : IsCondensable k A := isCondensable_map T k P.ι hT
  have : IsCommMonObj A := hA.1
  have : AdmitsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hM hA
  have h (X : P.FullSubcategory) : Centralizes (P.ι.obj X) A := hP _ X.property _ T.property
  have h' (X : (braidedCentralizer P).FullSubcategory) : Centralizes ((braidedCentralizer P).ι.obj X) A :=
    X.property _ T.property
  let F := LocalMod.freeFunctor P.ι h
  let F' := LocalMod.freeFunctor (braidedCentralizer P).ι h'
  let K : ObjectProperty (LocalMod A) := fun Y => ∃ X, Nonempty (Retract Y (F.obj X))
  have hK : IsThickMonoidal K := isThickMonoidal_retract_obj F
  have := IsThickMonoidal.isFusion_fullSubcategory k K
  have := IsThickMonoidal.isFusion_fullSubcategory k (braidedCentralizer K)
  have hFF' (X : P.FullSubcategory) (Y : (braidedCentralizer P).FullSubcategory) :
      Centralizes (F'.obj Y) (F.obj X) := by
    let G := braidedCentralizer fun Z : M => Z = A
    have hG (Z : G.FullSubcategory) : Centralizes (G.ι.obj Z) A := Z.property A rfl
    let X' : G.FullSubcategory := ⟨X.obj, fun _ e => e ▸ h X⟩
    let Y' : G.FullSubcategory := ⟨Y.obj, fun _ e => e ▸ h' Y⟩
    exact Centralizes.map (X := Y') (Y := X') (LocalMod.freeFunctor G.ι hG)
      (Centralizes.of_map G.ι (Y.property _ X.property))
  have hKK : K ≤ braidedCentralizer K := fun Y ⟨X, ⟨r⟩⟩ Y' ⟨X', ⟨r'⟩⟩ =>
    .of_retract r (Centralizes.of_retract r' (Centralizes.map F
      (Centralizes.of_map P.ι (hP _ X'.property _ X.property)))).symm
  have h1 : fusionGlobalFPDim (C := P.FullSubcategory) k = fusionGlobalFPDim (C := K.FullSubcategory) k * FPdim T :=
    FPdimCat_eq_mul_FPdim_of_retract k F T (LocalMod.finrank_hom_freeFunctor k P.ι h (Iso.refl A)) K
      (fun X => ⟨X, ⟨.refl _⟩⟩) fun _ hY => hY
  let T' : (braidedCentralizer P).FullSubcategory := ⟨A, hP A T.property⟩
  have h2 : fusionGlobalFPDim (C := (braidedCentralizer P).FullSubcategory) k =
      fusionGlobalFPDim (C := (braidedCentralizer K).FullSubcategory) k * FPdim T' := by
    refine FPdimCat_eq_mul_FPdim_of_retract k F' T'
      (LocalMod.finrank_hom_freeFunctor k (braidedCentralizer P).ι h' (Iso.refl A)) (braidedCentralizer K)
      (fun Y Z ⟨X, ⟨r⟩⟩ => (Centralizes.of_retract r (hFF' X Y).symm).symm) fun N hN => ?_
    have hN' : braidedCentralizer P N.X := fun Z hZ =>
      (LocalMod.centralize_of_centralize_free (h ⟨Z, hZ⟩) N
        (hN _ ⟨⟨Z, hZ⟩, ⟨.refl _⟩⟩).symm).symm
    obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hA.2.1 N (h' ⟨N.X, hN'⟩)
    exact ⟨⟨N.X, hN'⟩, ⟨i, r, hir⟩⟩
  let _ : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Monoidal := SubcategoryLift.monoidal K F _
  let _ : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Braided :=
    ⟨fun X Y => ObjectProperty.hom_ext K (Functor.Braided.braided (F := F) X Y)⟩
  have : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Additive := SubcategoryLift.additive K F _
  have : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Linear k := SubcategoryLift.linear K F _
  have h3 := FPdimCat_mul_FPdimCat_centralizer_of_anisotropic k
    (LocalMod.hasTrivialMugerCenter k hM hA) K hKK fun B _ hB =>
      nonempty_iso_unit_of_transparent k (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩) hmax h1 B hB
        fun Y => Centralizes.of_map K.ι (hKK _ Y.property _ B.property)
  rw [h1, h2, FPdim_fullSubcategory k P, FPdim_fullSubcategory k (braidedCentralizer P),
    ← LocalMod.FPdimCat_mul_FPdim_sq k hM hA, ← h3]
  change _ * FPdim A * (_ * FPdim A) = _
  ring

end CatLib.TensorCategory
