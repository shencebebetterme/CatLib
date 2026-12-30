/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Presentable.CentralFunctor
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.TensorCategory.Deligne.BraidedPairs
public import CatLib.TensorCategory.ModularDeligneProduct
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.TensorCategory.Center.Fusion
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
open CatLib
/-!
# Deligne products of three categories

* `CatLib.FusionCategory.RelativeProduct.exists_three_factors`: three non-degenerate braided fusion
  categories lie in their Deligne product as subcategories that centralize each other.
* `CatLib.FusionCategory.RelativeProduct.centralize_obj_of_isDeligneProduct`: what is centralized by the
  images of two categories is centralized by the image of their Deligne product.
-/

universe v u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits CatLib.TensorCategory

namespace CatLib.FusionCategory.RelativeProduct

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]

section Factors

variable [AdmitsFusion ℂ M] [AdmitsFusion ℂ N]

/-- Two non-degenerate braided fusion categories have a non-degenerate Deligne product. -/
theorem exists_isDeligneProduct (hM : HasTrivialMugerCenter M) (hN : HasTrivialMugerCenter N) :
    ∃ (P : Type (max 1 u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : AdmitsFusion ℂ P) (T : M × N ⥤ P)
      (_ : T.Monoidal), IsDeligneProduct ℂ T ∧ IsProdBraided T ∧ HasTrivialMugerCenter P := by
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := N)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := N)
  let _ : RigidCategory M := AdmitsMultitensor.rigidCategory ℂ M
  let _ : RigidCategory N := AdmitsMultitensor.rigidCategory ℂ N
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ M
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ N
  have hT := DeligneTensorProduct.isDeligneProduct_purePairs ℂ M N
  have hb := DeligneTensorProduct.isProdBraided_purePairs ℂ M N
  let _ : RigidCategory (DeligneTensorProduct.FusionProduct ℂ M N) := hT.nonempty_rigidCategory.some
  exact ⟨DeligneTensorProduct.FusionProduct ℂ M N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hT.isFusion, DeligneTensorProduct.purePairs ℂ M N, inferInstance, hT, hb,
    hasTrivialMugerCenter_of_isDeligneProduct hT hb hM hN⟩

variable {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [AdmitsFusion ℂ Q]

/-- Three braided fusion categories with trivial Müger centre lie in a braided fusion category with
trivial Müger centre, their Deligne product, as subcategories that centralize each other. -/
theorem exists_three_factors (hM : HasTrivialMugerCenter M) (hN : HasTrivialMugerCenter N)
    (hQ : HasTrivialMugerCenter Q) :
    ∃ (R : Type (max 1 u₁ u₂ u₃)) (_ : Category.{v} R) (_ : Preadditive R) (_ : Linear ℂ R)
      (_ : MonoidalCategory R) (_ : BraidedCategory R) (_ : AdmitsFusion ℂ R)
      (m : M ⥤ R) (_ : m.Braided) (n : N ⥤ R) (_ : n.Braided) (q : Q ⥤ R) (_ : q.Braided),
      HasTrivialMugerCenter R ∧ fusionGlobalFPDim (C := R) ℂ = fusionGlobalFPDim (C := M) ℂ * fusionGlobalFPDim (C := N) ℂ * fusionGlobalFPDim (C := Q) ℂ ∧
      m.Additive ∧ m.Linear ℂ ∧ n.Additive ∧ n.Linear ℂ ∧ q.Additive ∧ q.Linear ℂ ∧
      (∀ x y, Centralizes (m.obj x) (n.obj y)) ∧ (∀ x y, Centralizes (m.obj x) (q.obj y)) ∧
      ∀ x y, Centralizes (n.obj x) (q.obj y) := by
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ := exists_isDeligneProduct hM hN
  obtain ⟨R, _, _, _, _, _, _, S, _, hS, hb', hR⟩ := exists_isDeligneProduct hP hQ
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : Fact (IsProdBraided S) := ⟨hb'⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  have := hS.additive_fstFunctor
  have := hS.linear_fstFunctor
  have := hS.additive_sndFunctor
  have := hS.linear_sndFunctor
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fstFunctor T ⋙ fstFunctor S, inferInstance, sndFunctor T ⋙ fstFunctor S,
    inferInstance, sndFunctor S, inferInstance, hR, by rw [hS.FPdimCat_eq_mul, hT.FPdimCat_eq_mul],
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x y => ?_, fun x y => PrTensorLemmas.centralize_sectL_sectR hb' _ _,
    fun x y => PrTensorLemmas.centralize_sectL_sectR hb' _ _⟩
  exact Centralizes.map (fstFunctor S) (PrTensorLemmas.centralize_sectL_sectR hb x y)

end Factors

omit [MonoidalCategory M] [BraidedCategory M] [MonoidalCategory N] [BraidedCategory N] in
/-- An object that is centralized by the images of `M` and `N` is centralized by the image of their
Deligne product. -/
theorem centralize_obj_of_isDeligneProduct {P : Type u₃} [Category.{v} P] [Preadditive P]
    [Linear ℂ P] {R : Type u₄} [Category.{v} R] [Preadditive R] [MonoidalCategory R]
    [BraidedCategory R] [MonoidalPreadditive R] {T : M × N ⥤ P} (hT : IsDeligneProduct ℂ T)
    (Φ : P ⥤ R) [Φ.Additive] {F : M ⥤ R} {G : N ⥤ R} (e : T ⋙ Φ ≅ F.prod G ⋙ tensor R) {Z : R}
    (hF : ∀ x, Centralizes (F.obj x) Z) (hG : ∀ y, Centralizes (G.obj y) Z) (X : P) :
    Centralizes (Φ.obj X) Z := by
  obtain ⟨n, x, y, b, ⟨hb⟩, ⟨i⟩⟩ := hT.exists_biproduct X
  exact Centralizes.of_iso_left (Φ.mapIso i) (Centralizes.of_isBilimit (isBilimitOfPreserves Φ hb)
    fun j => Centralizes.of_iso_left (e.app (x j, y j)).symm ((hF (x j)).tensor_left (hG (y j))))

end CatLib.FusionCategory.RelativeProduct
