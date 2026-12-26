/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SuperVec
public import CatLib.Models.GradedVec.Scalar.SVecBridge
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.Models.GradedVec.Scalar.SimpleFamily
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import CatLib.TensorCategory.SlightlyDegenerate

@[expose] public section
open CatLib
/-! # Slightly degenerate braided fusion categories: first properties -/

universe w v v₁ v₂ u u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory groupCohomology

section Fermion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C]

/-- A slightly degenerate braided fusion category has a simple transparent fermion `δ`: a
simple transparent object whose self-braiding is `-𝟙`, with `δ ⊗ δ ≅ 𝟙` and `δ` not
isomorphic to the unit object.  It is the object of the Müger centre that corresponds to the
odd line, and every simple transparent object is isomorphic to the unit object or to `δ`. -/
theorem IsBraidedEquivalent.exists_simple_fermion
    (h : IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SuperVec k).1) :
    ∃ δ : C, mugerCenter C δ ∧ Simple δ ∧ (β_ δ δ).hom = -𝟙 (δ ⊗ δ) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ ¬ Nonempty (δ ≅ 𝟙_ C) ∧
      ∀ X : C, mugerCenter C X → Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ δ) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  have : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  let f : VecG k (AbelianThreeCocycle.associator (VecG.sVecCocycle k)) :=
    VecG.single k _ (Multiplicative.ofAdd 1)
  let X' : (mugerCenter C).FullSubcategory := F.objPreimage f
  let e : F.obj X' ≅ f := F.objObjPreimageIso f
  have h1 : (β_ (F.obj X') (F.obj X')).hom = -𝟙 _ :=
    braiding_self_eq_neg_id_of_iso (C := VecG k (AbelianThreeCocycle.associator
      (VecG.sVecCocycle k))) e (VecG.braiding_single_sVec k)
  have h2 : (β_ X' X').hom = -𝟙 _ := braiding_self_eq_neg_id_of_map (k := k) F h1
  have hs : Simple X' := by
    have : Simple (F.obj X') := @Simple.of_iso _ _ _ _ _ (VecG.single_simple _) e
    exact (simple_obj_iff F X').1 this
  refine ⟨X'.obj, X'.property,
    (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) X').1 hs, ?_, ?_, ?_, ?_⟩
  · have h3 := congrArg (mugerCenter C).ι.map h2
    rw [Functor.map_neg, CategoryTheory.Functor.map_id] at h3
    exact h3
  · obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
      (ω := AbelianThreeCocycle.associator (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)
    let i : F.obj (X' ⊗ X') ≅ F.obj (𝟙_ _) :=
      (Functor.Monoidal.μIso F X' X').symm ≪≫ (e ⊗ᵢ e) ≪≫ t ≪≫ Functor.Monoidal.εIso F
    exact ⟨(mugerCenter C).ι.mapIso (F.preimageIso i)⟩
  · rintro ⟨j⟩
    let j' : X' ≅ 𝟙_ _ := (mugerCenter C).ι.preimageIso j
    have h4 : Nonempty (VecG.single k (AbelianThreeCocycle.associator (VecG.sVecCocycle k))
        (Multiplicative.ofAdd (1 : ZMod 2)) ≅ VecG.single k _ 1) :=
      ⟨e.symm ≪≫ F.mapIso j' ≪≫ (Functor.Monoidal.εIso F).symm⟩
    exact absurd (congrArg Multiplicative.toAdd (VecG.single_iso_iff.1 h4)) (by decide)
  · intro X hX hXs
    let Y : (mugerCenter C).FullSubcategory := ⟨X, hX⟩
    have hY : Simple Y :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k (mugerCenter C) Y).2 hXs
    obtain ⟨g, ⟨φ⟩, -⟩ := VecG.existsUnique_iso_single_of_simple _ (F.obj Y) (simple_obj F Y)
    have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      decide
    rcases hg g with rfl | rfl
    · exact Or.inl ⟨(mugerCenter C).ι.mapIso (F.preimageIso (φ ≪≫ Functor.Monoidal.εIso F))⟩
    · exact Or.inr ⟨(mugerCenter C).ι.mapIso (F.preimageIso (φ ≪≫ e.symm))⟩

end Fermion

end CatLib.TensorCategory

namespace CatLib.IsSlightlyDegenerate
open CategoryTheory MonoidalCategory TensorCategory
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C]

/-- The matrix formulation in the complex case follows by identifying the action
of the parity generator on homogeneous coordinates. -/
theorem iff_matrix :
    IsSlightlyDegenerate ℂ C ↔
      IsBraidedEquivalent ℂ (mugerCenter C).FullSubcategory (SuperVec ℂ).1 := by
  rw [SuperCenter.slightlyDegenerate_iff]
  exact ⟨fun h => h.trans VecG.isBraidedEquivalent_sVec.symm,
    fun h => h.trans VecG.isBraidedEquivalent_sVec⟩

/-- The odd line generates the transparent simples together with the tensor unit. -/
theorem exists_simple_fermion [AdmitsFusion ℂ C] (h : IsSlightlyDegenerate ℂ C) :
    ∃ δ : C, mugerCenter C δ ∧ Simple δ ∧ (β_ δ δ).hom = -𝟙 (δ ⊗ δ) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ ¬ Nonempty (δ ≅ 𝟙_ C) ∧
      ∀ X : C, mugerCenter C X → Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ δ) :=
  (iff_matrix.mp h).exists_simple_fermion

end CatLib.IsSlightlyDegenerate
