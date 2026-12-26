/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.FPdimCatSq
public import CatLib.CategoryTheory.Semisimple.AdditiveExtension
public import CatLib.TensorCategory.CentralAlgebra.Central
public import CatLib.TensorCategory.CentralAlgebra.Dimension
public import CatLib.TensorCategory.CentralMod.Central
public import CatLib.TensorCategory.CentralMod.Connected
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.TensorCategory.ComponentCenter
public import CatLib.TensorCategory.EssSurjFPdim
public import CatLib.TensorCategory.FPdimCatEquivalence
public import CatLib.TensorCategory.FPdimCatLowerBound
public import CatLib.TensorCategory.Gauging.SplittingMap
public import CatLib.TensorCategory.UnitComponentFamily
public import CatLib.FusionCategory.Witt.FullyFaithful

@[expose] public section
/-! # Cancellation of a Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

universe w v u u₁ u₂ v₁ v₂

noncomputable section

namespace CatLib.TensorCategory

section Map

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A]

/-- The image of a separable algebra under a monoidal functor is separable. -/
theorem isSeparableAlgebra_obj (h : IsSeparableAlgebra A) : IsSeparableAlgebra (F.obj A) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨F.map s ≫ δ F A A, ?_, ?_, ?_⟩
  · rw [Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, h1,
      F.map_id]
  · have e := congrArg (fun f => Functor.LaxMonoidal.μ F A A ≫ F.map f ≫ δ F A A) h2
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at e
    simp only [Functor.obj.μ_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    exact e
  · have e := congrArg (fun f => Functor.LaxMonoidal.μ F A A ≫ F.map f ≫ δ F A A) h3
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at e
    simp only [Functor.obj.μ_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    exact e

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The image of a connected étale algebra under a fully faithful braided linear functor is
connected étale. -/
theorem isCondensable_map [BraidedCategory C] [BraidedCategory D] (G : C ⥤ D) [G.Braided]
    [G.Additive] [G.Linear k] [G.Full] [G.Faithful] (h : IsCondensable k A) :
    IsCondensable k (G.obj A) := by
  have := h.1
  refine ⟨Gauging.isCommMonObj_map G, isSeparableAlgebra_obj G A h.2.1, ?_⟩
  let l : (𝟙_ C ⟶ A) →ₗ[k] (G.obj (𝟙_ C) ⟶ G.obj A) := G.mapLinearMap k
  have hb : Function.Bijective l := ⟨fun f g hfg => G.map_injective hfg, G.map_surjective⟩
  rw [← h.2.2, (LinearEquiv.ofBijective l hb).finrank_eq]
  exact (Linear.homCongr k (Functor.Monoidal.εIso G) (Iso.refl _)).finrank_eq

end Map

end CatLib.TensorCategory

end
