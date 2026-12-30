/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Simples
public import CatLib.TensorCategory.Center.Transport
public import CatLib.FusionCategory.ModularExtension.Mext.CanonicalAlgebraHom
public import CatLib.FusionCategory.ModularExtension.Relative.CentralFactor
public import CatLib.FusionCategory.ModularExtension.Relative.CentralPairs
public import CatLib.FusionCategory.ModularExtension.Relative.Character
public import CatLib.FusionCategory.ModularExtension.Relative.Extension
public import CatLib.TensorCategory.StrongFrobenius.Core
public import CatLib.TensorCategory.Deligne.FPDimension

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# A fusion category as the modules over a canonical algebra

Let `B` be a braided fusion category with braided functors `ι₁ : B ⥤ M₁` and `ι₂ : B ⥤ M₂`, the
second one full, and let `L = ⨁ₓ T (ι₁ x*, ι₂ x)` be the canonical algebra of `B` in the Deligne
product `P` of `M₁`, with the reverse braiding, and `M₂`. Let `F` be a fusion category with braided
functors from `M₁`, with the reverse braiding, and from `M₂` to its Drinfeld centre, which are full
and faithful to `F`, have values that centralize each other and agree on `B` in `F`. If they have no
other common values in `F` than those of `B`, and `F` has the dimension of the category of modules
over `L`, then `F` is this category: `CatLib.TensorCategory.canonicalAlgebra.exists_equivalence`.

* `CatLib.TensorCategory.canonicalAlgebra.exists_character`: the algebra map from the image of `L` in `F` to the
  unit object.
* `CatLib.TensorCategory.canonicalAlgebra.FPdim_eq`: the dimension of `L` is that of `B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₁ v u₁ u₂ u₃ u₄ u₅

namespace CatLib.TensorCategory

section Support

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [AdmitsFusion k D]
  {F : Type u₃} [Category.{v} F] [Preadditive F] [Linear k F] [MonoidalCategory F] [AdmitsFusion k F]
  [MonoidalPreadditive F]

include k in
omit [IsAlgClosed k] in
/-- Full and faithful monoidal functors `S` and `S'` between fusion categories agree at `m` and the
dual of `n` when there is a morphism `S m ⊗ S' n ⟶ 𝟙` that is not zero. -/
theorem nonempty_iso_obj_rightDual (S : C ⥤ F) [S.Additive] [S.Linear k] [S.Full] [S.Faithful]
    (S' : D ⥤ F) [S'.Monoidal] [S'.Additive] [S'.Linear k] [S'.Full] [S'.Faithful] {m : C} {n : D}
    (hm : Simple m) (hn : Simple n) {g : S.obj m ⊗ S'.obj n ⟶ 𝟙_ F} (hg : g ≠ 0) :
    Nonempty (S.obj m ≅ S'.obj nᘁ) := by
  let _ := CatLib.mapExactPairing S' n nᘁ
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := F)
  have := simple_map_of_full k S m
  have : Simple nᘁ := AdmitsMultitensor.simple_of_exactPairing k n nᘁ
  have := simple_map_of_full k S' nᘁ
  have := AdmitsLocallyFinite.hasKernels k F
  have h : CatLib.FusionCategory.GluingAlgebra.bend (S'.obj nᘁ) g ≠ 0 := fun h0 => hg (by
    rw [← CatLib.FusionCategory.GluingAlgebra.bend_tensorHom_id_comp_evaluation (S'.obj nᘁ) g, h0,
      MonoidalPreadditive.zero_tensor, zero_comp])
  have := isIso_of_hom_simple h
  exact ⟨asIso (CatLib.FusionCategory.GluingAlgebra.bend (S'.obj nᘁ) g)⟩

end Support

namespace canonicalAlgebra

open CanonicalAlgebra CatLib.FusionCategory.GluingAlgebra

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [AdmitsFusion ℂ B]
  {M₁ : Type u₂} [Category.{v} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalCategory M₁]
  [BraidedCategory M₁]
  {M₂ : Type u₃} [Category.{v} M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalCategory M₂]
  [BraidedCategory M₂]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι₁ : B ⥤ M₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear ℂ]
  (ι₂ : B ⥤ M₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear ℂ]
  (T : RevBraided M₁ × M₂ ⥤ P) [T.Monoidal]
  [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

omit [BraidedCategory P] hb [Linear ℂ F] [MonoidalLinear ℂ F] in
/-- The character of the canonical algebra that is given by a monoidal isomorphism. -/
theorem exists_character (G : P ⥤ F) [G.Monoidal] [G.Additive] (S : B ⥤ F) [S.Monoidal]
    (h : MonoidallyIso (pairFunctor ι₁ ι₂ T ⋙ G) (tensor B ⋙ S)) :
    ∃ (e : G.obj (canonicalAlgebra ι₁ ι₂ T) ⟶ 𝟙_ F),
      (Functor.LaxMonoidal.ε G ≫ G.map MonObj.one ≫ e = 𝟙 (𝟙_ F)) ∧
      (Functor.LaxMonoidal.μ G _ _ ≫ G.map MonObj.mul ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ F)).hom) ∧
      ∀ [S.Full] (x y : B) (g : G.obj ((pairFunctor ι₁ ι₂ T).obj (x, y)) ⟶ 𝟙_ F),
        ∃ t : (pairFunctor ι₁ ι₂ T).obj (x, y) ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨e, h₀, h₁, h₂⟩ := CatLib.FusionCategory.GluingAlgebra.exists_character
    (fun c : SimpleClass B => (c.rep)ᘁ) (isBilinear_pairFunctor ι₁ ι₂ hT.out)
    (isSplitSemisimple_out ℂ inferInstance) G S ψ
  refine ⟨e, h₁, h₂, fun {_} x y g => ?_⟩
  obtain ⟨f, hf⟩ := S.map_surjective (ψ.inv.app (x, y) ≫ g ≫ Functor.LaxMonoidal.ε S)
  refine ⟨_, (h₀ f).trans ?_⟩
  rw [hf]
  simp

variable [AdmitsFusion ℂ M₁] [AdmitsFusion ℂ M₂]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory M₁]
  [BraidedCategory M₂] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
  [ι₁.Braided] [ι₁.Additive] [Functor.Linear ℂ ι₁] [ι₂.Braided] [ι₂.Additive]
  [Functor.Linear ℂ ι₂] [T.Monoidal] hb [Linear ℂ F] [MonoidalPreadditive F] [MonoidalLinear ℂ F] in
/-- A character of the canonical algebra `L` through which every morphism from a value of the
functor of pairs factors is universal: every morphism `G X ⟶ 𝟙` factors through it, if only the
values of the functor of pairs have such morphisms. -/
theorem exists_map_comp_eq (G : P ⥤ F) [G.Additive] (e : G.obj (canonicalAlgebra ι₁ ι₂ T) ⟶ 𝟙_ F)
    (he : ∀ (x y : B) (g : G.obj ((pairFunctor ι₁ ι₂ T).obj (x, y)) ⟶ 𝟙_ F),
      ∃ t : (pairFunctor ι₁ ι₂ T).obj (x, y) ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g)
    (hG : ∀ (m : RevBraided M₁) (n : M₂) (g : G.obj (T.obj (m, n)) ⟶ 𝟙_ F), Simple m → Simple n →
      g ≠ 0 → ∃ x y : B, Nonempty (m ≅ (RevBraided.toRev ι₁).obj x) ∧ Nonempty (n ≅ ι₂.obj y))
    (X : P) (g : G.obj X ⟶ 𝟙_ F) : ∃ t : X ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g := by
  obtain ⟨D⟩ := hT.out.nonempty_decomposition_out X
  have h (j : Fin D.n) : ∃ t, G.map t ≫ e = G.map (D.ι j) ≫ g := by
    by_cases h0 : G.map (D.ι j) ≫ g = 0
    · exact ⟨0, by rw [h0, G.map_zero, zero_comp]⟩
    · obtain ⟨x, y, ⟨a⟩, ⟨b⟩⟩ := hG _ _ _ inferInstance inferInstance h0
      let i : T.obj ((D.idx j).1.rep, (D.idx j).2.rep) ≅ (pairFunctor ι₁ ι₂ T).obj (x, y) :=
        T.mapIso (a.prod b)
      obtain ⟨t, ht⟩ := he x y (G.map i.inv ≫ G.map (D.ι j) ≫ g)
      refine ⟨i.hom ≫ t, ?_⟩
      rw [G.map_comp, Category.assoc, ht, ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id,
        Category.id_comp]
  choose t ht using h
  refine ⟨∑ j, D.π j ≫ t j, ?_⟩
  rw [G.map_sum, Preadditive.sum_comp]
  calc ∑ j, G.map (D.π j ≫ t j) ≫ e = ∑ j, G.map (D.π j ≫ D.ι j) ≫ g :=
        Finset.sum_congr rfl fun j _ => by
          rw [G.map_comp, Category.assoc, ht, G.map_comp, Category.assoc]
    _ = g := by rw [← Preadditive.sum_comp, ← G.map_sum, D.total, G.map_id, Category.id_comp]

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory P] [MonoidalPreadditive P]
  [Functor.Linear ℂ ι₁] [Functor.Linear ℂ ι₂] hb in
/-- The canonical algebra has the dimension of the category. -/
theorem FPdim_eq [AdmitsFusion ℂ P] : FPdim (canonicalAlgebra ι₁ ι₂ T) = fusionGlobalFPDim (C := B) ℂ := by
  classical
  let e := Fintype.equivFin (SimpleClass B)
  let S : Fin (Fintype.card (SimpleClass B)) → P := fun i =>
    summand (pairFunctor ι₁ ι₂ T) (fun c : SimpleClass B => c.rep)
      (fun c : SimpleClass B => (c.rep)ᘁ) (e.symm i)
  let φ : ⨁ S ≅ canonicalAlgebra ι₁ ι₂ T :=
    biproduct.whiskerEquiv e.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso φ]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [fusionGlobalFPDim_eq_sum, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := AdmitsLocallyFinite.toAbelian ℂ B
  let _ := AdmitsLocallyFinite.toAbelian ℂ (RevBraided M₁)
  let _ := AdmitsLocallyFinite.toAbelian ℂ M₂
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := B)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian ℂ (RevBraided.toRev ι₁)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian ℂ ι₂
  change FPdim (T.obj ((RevBraided.toRev ι₁).obj ((e.symm i).rep)ᘁ, ι₂.obj (e.symm i).rep)) = _
  rw [hT.out.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj ℂ ℂ (RevBraided.toRev ι₁),
    FrobeniusPerron.FPdim_map_obj ℂ ℂ ι₂,
    show FPdim (((e.symm i).rep)ᘁ : B) = FPdim (e.symm i).rep from
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (e.symm i).rep
        (((e.symm i).rep)ᘁ : B), sq]

variable [AdmitsFusion ℂ P] [MonoidalLinear ℂ P] [AdmitsFusion ℂ F] {A : P} [MonObj A] [IsCommMonObj A]

/-- **Reconstruction.** A fusion category `F` with functors `x₁` and `x₂` to its centre that agree
on `B`, as described above, is the category of modules over the canonical algebra, or over an
algebra `A` isomorphic to it: there is a braided functor `Φ` to the centre of `F` extending `x₁` and
`x₂`, and an equivalence `K` from the modules over `A` to `F` that carries the free module on `X` to
`Φ X`. -/
theorem exists_equivalence [ι₂.Full] (hA : IsConnectedEtaleAlgebraObject ℂ A) (i : canonicalAlgebra ι₁ ι₂ T ≅ A)
    [IsMonHom i.hom] (x₁ : RevBraided M₁ ⥤ Center F) [x₁.Braided] [x₁.Additive]
    [x₁.Linear ℂ] [(x₁ ⋙ Center.forget F).Full] [(x₁ ⋙ Center.forget F).Faithful]
    (x₂ : M₂ ⥤ Center F) [x₂.Braided] [x₂.Additive] [x₂.Linear ℂ]
    [(x₂ ⋙ Center.forget F).Full] [(x₂ ⋙ Center.forget F).Faithful]
    (hc : ∀ X Y, Centralizes (x₁.obj X) (x₂.obj Y))
    (hσ : MonoidallyIso (RevBraided.toRev ι₁ ⋙ x₁ ⋙ Center.forget F)
      (ι₂ ⋙ x₂ ⋙ Center.forget F))
    (hJ : ∀ X Y, Nonempty ((x₁ ⋙ Center.forget F).obj X ≅
      (x₂ ⋙ Center.forget F).obj Y) → ∃ b : B, Nonempty (Y ≅ ι₂.obj b))
    (hF : fusionGlobalFPDim (C := F) ℂ * fusionGlobalFPDim (C := B) ℂ ≤ fusionGlobalFPDim (C := M₁) ℂ * fusionGlobalFPDim (C := M₂) ℂ) :
    ∃ (Φ : P ⥤ Center F) (_ : Φ.Braided) (K : ProjMod A ⥤ F) (_ : K.Monoidal),
      Φ.Additive ∧ Φ.Linear ℂ ∧ MonoidallyIso (T ⋙ Φ) (x₁.prod x₂ ⋙ tensor (Center F)) ∧
        K.IsEquivalence ∧ K.Additive ∧ K.Linear ℂ ∧
          MonoidallyIso (ProjMod.free A ⋙ K) (Φ ⋙ Center.forget F) := by
  let U := Center.forget F
  have : HasFiniteBiproducts F := AdmitsLocallyFinite.hasFiniteBiproducts ℂ F
  have : HasFiniteBiproducts (Center F) := CenterBiproduct.hasFiniteBiproducts
  obtain ⟨Φ, _, _, _, hΦ⟩ := hT.out.exists_extension_monoidallyIso hb.out x₁ x₂ hc
  let J := (RevBraided.toRev ι₁).prod ι₂
  let S := (ι₂ ⋙ x₂) ⋙ U
  have h₁ : MonoidallyIso ((J ⋙ T) ⋙ Φ ⋙ U) (J ⋙ ((x₁.prod x₂ ⋙ tensor (Center F)) ⋙ U)) :=
    (MonoidallyIso.assoc J T (Φ ⋙ U)).trans
      (((MonoidallyIso.assoc T Φ U).symm.trans (hΦ.comp_right U)).comp_left J)
  have h₂ : MonoidallyIso (J ⋙ ((x₁.prod x₂ ⋙ tensor (Center F)) ⋙ U))
      (((RevBraided.toRev ι₁ ⋙ x₁).prod (ι₂ ⋙ x₂) ⋙ tensor (Center F)) ⋙ U) :=
    (MonoidallyIso.assoc J (x₁.prod x₂ ⋙ tensor (Center F)) U).symm.trans
      (((MonoidallyIso.assoc J (x₁.prod x₂) (tensor (Center F))).symm.trans
        ((MonoidallyIso.prod_comp (RevBraided.toRev ι₁) ι₂ x₁ x₂).comp_right _)).comp_right U)
  have h₃ := Center.monoidallyIso_prod_tensor (RevBraided.toRev ι₁ ⋙ x₁) (ι₂ ⋙ x₂)
    ((MonoidallyIso.assoc (RevBraided.toRev ι₁) x₁ U).trans
      (hσ.trans (MonoidallyIso.assoc ι₂ x₂ U).symm))
  have h₄ : MonoidallyIso (pairFunctor ι₁ ι₂ T ⋙ Φ ⋙ U) (tensor B ⋙ S) :=
    h₁.trans (h₂.trans (h₃.trans (MonoidallyIso.assoc (tensor B) (ι₂ ⋙ x₂) U)))
  have : S.Full := inferInstanceAs (ι₂ ⋙ (x₂ ⋙ U)).Full
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_character ι₁ ι₂ T (Φ ⋙ U) S h₄
  have hsupp (m : RevBraided M₁) (n : M₂) (g : (Φ ⋙ U).obj (T.obj (m, n)) ⟶ 𝟙_ F) (hm : Simple m)
      (hn : Simple n) (hg : g ≠ 0) : ∃ x y : B, Nonempty (m ≅ (RevBraided.toRev ι₁).obj x) ∧
        Nonempty (n ≅ ι₂.obj y) := by
    let _ : RightRigidCategory M₂ := (AdmitsMultitensor.rigidCategory ℂ M₂).toRightRigidCategory
    obtain ⟨θ, _⟩ := hΦ
    obtain ⟨σ, _⟩ := hσ
    let g' : (x₁ ⋙ U).obj m ⊗ (x₂ ⋙ U).obj n ⟶ 𝟙_ F := (U).map (θ.inv.app (m, n)) ≫ g
    have hg' : g' ≠ 0 := fun h0 => by
      have h1 : (U).map (θ.hom.app (m, n)) ≫ (U).map (θ.inv.app (m, n)) ≫ g = g := by
        rw [← (U).map_comp_assoc, Iso.hom_inv_id_app, (U).map_id]
        exact Category.id_comp g
      exact hg (h1.symm.trans ((congrArg (_ ≫ ·) h0).trans comp_zero))
    obtain ⟨a⟩ := nonempty_iso_obj_rightDual (k := ℂ) (x₁ ⋙ U) (x₂ ⋙ U) hm hn hg'
    obtain ⟨b, ⟨c⟩⟩ := hJ m nᘁ ⟨a⟩
    obtain ⟨y, ⟨p⟩⟩ := AdmitsMultitensor.exists_leftDual ℂ b
    let _ := CatLib.mapExactPairing ι₂ y b
    exact ⟨b, y, ⟨(x₁ ⋙ U).preimageIso (a ≪≫ (x₂ ⋙ U).mapIso c ≪≫ (σ.app b).symm)⟩,
      ⟨leftDualIso (inferInstance : ExactPairing n nᘁ) (exactPairingCongrRight c)⟩⟩
  have he₄ := exists_map_comp_eq ι₁ ι₂ T (Φ ⋙ U) e he₃ hsupp
  have := hA.1.1
  let G := Φ ⋙ U
  let e' : G.obj A ⟶ 𝟙_ F := G.map i.inv ≫ e
  have he₁' : Functor.LaxMonoidal.ε G ≫ G.map MonObj.one ≫ e' = 𝟙 (𝟙_ F) := by
    rw [← he₁, ← Functor.map_comp_assoc, IsMonHom.one_hom]
  have he₂' : Functor.LaxMonoidal.μ G A A ≫ G.map MonObj.mul ≫ e' =
      (e' ⊗ₘ e') ≫ (λ_ (𝟙_ F)).hom := by
    rw [← Functor.map_comp_assoc, IsMonHom.mul_hom, G.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, he₂, tensorHom_comp_tensorHom_assoc]
  have he₄' (X : P) (g : G.obj X ⟶ 𝟙_ F) : ∃ t : X ⟶ A, G.map t ≫ e' = g := by
    obtain ⟨t, ht⟩ := he₄ X g
    exact ⟨t ≫ i.hom, by rw [← ht, ← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩
  have hFP : fusionGlobalFPDim (C := F) ℂ * FPdim A ≤ fusionGlobalFPDim (C := P) ℂ := by
    rw [← FrobeniusPerron.FPdim_eq_of_iso i, FPdim_eq, hT.out.FPdimCat_eq_mul]
    exact hF
  obtain ⟨K, hK, h⟩ := ProjMod.exists_equivalence_of_central ℂ hA Φ e' he₁' he₂' he₄' hFP
  exact ⟨Φ, inferInstance, K, hK, inferInstance, inferInstance, hΦ, h⟩

end canonicalAlgebra

end CatLib.TensorCategory
