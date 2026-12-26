/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.CategoryTheory.Semisimple.TensorClass
public import CatLib.GroupTheory.AbelianThreeCocycle.Cyclic
public import CatLib.CategoryTheory.Abelian.DeligneProduct.FirstVariable
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Simples
public import CatLib.TensorCategory.Pivotal.CyclicTrace
public import CatLib.TensorCategory.Pivotal.HaarDecomposition
public import CatLib.TensorCategory.DeligneProductPremodular
public import CatLib.TensorCategory.LocalModule.FreeMonodromy
public import CatLib.TensorCategory.MugerCenterSimple
public import CatLib.Models.GradedVec.Scalar.Braided.Laws
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
open CatLib
/-! # The Deligne product of two modular categories is modular -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

section Linear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- In a Deligne product, `T (f₀, g) = T (f₀, g')` for a non-zero morphism `f₀` only if
`g = g'`. -/
theorem IsDeligneProduct.eq_of_map_eq_right (hT : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    {f₀ : X ⟶ X'} {g g' : Y ⟶ Y'} (hf : f₀ ≠ 0)
    (h : T.map (Prod.mkHom f₀ g) = T.map (Prod.mkHom f₀ g')) : g = g' := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  rw [← he, ← he] at h
  have h1 : f₀ ⊗ₜ[k] (g - g') = 0 := by
    rw [TensorProduct.tmul_sub, e.injective h, sub_self]
  rcases (tmul_eq_zero_iff _ _).1 h1 with h2 | h2
  · exact absurd h2 hf
  · exact sub_eq_zero.1 h2

end Linear

section Transparent

open Functor.LaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` is transparent and `Y` is not a zero object, then `X` is transparent. -/
theorem IsProdBraided.mugerCenter_left (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X : C} {Y : D} (hY : 𝟙 Y ≠ 0) (h : mugerCenter E (T.obj (X, Y))) : mugerCenter C X := by
  rw [mugerCenter_iff] at h ⊢
  intro X'
  rw [centralize_iff]
  have h1 := hb.doubleBraiding X X' Y (𝟙_ D)
  have h2 : (β_ (T.obj (X, Y)) (T.obj (X', 𝟙_ D))).hom ≫
      (β_ (T.obj (X', 𝟙_ D)) (T.obj (X, Y))).hom = 𝟙 _ := h _
  have h3 : (β_ Y (𝟙_ D)).hom ≫ (β_ (𝟙_ D) Y).hom = 𝟙 (Y ⊗ 𝟙_ D) := Centralizes.unit_right Y
  rw [h2, Category.id_comp, h3] at h1
  have hne : 𝟙 (Y ⊗ 𝟙_ D) ≠ 0 := fun h0 => hY (by
    rw [← (ρ_ Y).inv_hom_id, ← Category.id_comp (ρ_ Y).hom, h0, zero_comp, comp_zero])
  refine hT.eq_of_map_eq hne ?_
  rw [← cancel_epi (μ T (X, Y) (X', 𝟙_ D)), ← h1]
  exact ((congrArg (μ T (X, Y) (X', 𝟙_ D) ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` is transparent and `X` is not a zero object, then `Y` is transparent. -/
theorem IsProdBraided.mugerCenter_right (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (h : mugerCenter E (T.obj (X, Y))) : mugerCenter D Y := by
  rw [mugerCenter_iff] at h ⊢
  intro Y'
  rw [centralize_iff]
  have h1 := hb.doubleBraiding X (𝟙_ C) Y Y'
  have h2 : (β_ (T.obj (X, Y)) (T.obj (𝟙_ C, Y'))).hom ≫
      (β_ (T.obj (𝟙_ C, Y')) (T.obj (X, Y))).hom = 𝟙 _ := h _
  have h3 : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 (X ⊗ 𝟙_ C) := Centralizes.unit_right X
  rw [h2, Category.id_comp, h3] at h1
  have hne : 𝟙 (X ⊗ 𝟙_ C) ≠ 0 := fun h0 => hX (by
    rw [← (ρ_ X).inv_hom_id, ← Category.id_comp (ρ_ X).hom, h0, zero_comp, comp_zero])
  refine hT.eq_of_map_eq_right hne ?_
  rw [← cancel_epi (μ T (X, Y) (𝟙_ C, Y')), ← h1]
  exact ((congrArg (μ T (X, Y) (𝟙_ C, Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

end Transparent

section Modular

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [RightRigidCategory C] [RightRigidCategory D] in
/-- **The Müger centre of a Deligne product.**  Let a monoidal functor `T : C × D ⥤ E` exhibit
`E` as the Deligne product of two braided fusion categories over an algebraically closed field,
compatibly with the braidings.  If the Müger centres of `C` and `D` are trivial, so is the
Müger centre of `E`: a transparent simple object of `E` is some `T (X, Y)` with `X` and `Y`
simple and transparent, hence isomorphic to the unit objects. -/
theorem hasTrivialMugerCenter_of_isDeligneProduct [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) : HasTrivialMugerCenter E := by
  have hE : AdmitsFusion k E := isFusion_of_isDeligneProduct hT
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := E)
  have : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have : Simple (𝟙_ D) := AdmitsTensor.simple_unit k D
  have : Simple (𝟙_ E) := AdmitsTensor.simple_unit k E
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC hD ⊢
  intro Z hZ hZT
  obtain ⟨X, Y, g, p, hX, hY, hgp⟩ := hT.exists_simple_retract (id_nonzero Z)
  have hS : Simple (T.obj (X, Y)) := hT.simple_obj hX hY
  have hg : g ≠ 0 := fun h0 => id_nonzero (T.obj (X, Y)) (by rw [← hgp, h0, zero_comp])
  have := AdmitsLocallyFinite.hasKernels k E
  have : IsIso g := isIso_of_hom_simple hg
  have hXY : mugerCenter E (T.obj (X, Y)) := centralizer_of_iso (asIso g).symm hZT
  obtain ⟨eX⟩ := hC X hX (hb.mugerCenter_left hT (id_nonzero Y) hXY)
  obtain ⟨eY⟩ := hD Y hY (hb.mugerCenter_right hT (id_nonzero X) hXY)
  exact ⟨(asIso g).symm ≪≫ T.mapIso (eX.prod eY) ≪≫ (Functor.Monoidal.εIso T).symm⟩

end Modular

end CatLib.TensorCategory
