/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:39:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallTwist
public import CatLib.FusionCategory.Frobenius.SimpleColors
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-! # Transport of the full color hypotheses to a small model

Both the category and the index of the diagonal family can change
universes. The model uses a braided equivalence and a bijection on
the colors, so the sum and its twist are preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {I : Type*} {J : Type} [Fintype I] [Fintype J] (F : I → C) (e : C ≌ D) (σ : J ≃ I)

def modelColors : J → D := fun j => e.functor.obj (F (σ j))

variable [e.functor.Linear ℂ]

def modelSumIso : (⨁ modelColors F e σ) ≅ e.functor.obj (⨁ F) :=
  let := Functor.additive_of_preserves_binary_products e.functor
  (e.functor.mapBiproduct (F ∘ σ)).symm ≪≫
    e.functor.mapIso (biproduct.whiskerEquiv σ fun _ => Iso.refl _)

theorem model_full [e.functor.Monoidal] (h : FullColors F) :
    FullColors (modelColors F e σ) := by
  let := Functor.additive_of_preserves_binary_products e.functor
  constructor
  · intro j
    let := h.simple (σ j)
    exact simple_obj e.functor _
  · intro i j ne f
    obtain ⟨g,hg⟩ := e.functor.map_surjective (show e.functor.obj (F (σ i)) ⟶
      e.functor.obj (F (σ j)) from f)
    rw [h.separate _ _ (σ.injective.ne ne) g, e.functor.map_zero] at hg
    exact hg.symm
  · rw [fusionFPDim_iso ℂ (modelSumIso F e σ),
      fusionFPDim_map ℂ e.functor (fun x y => (Functor.Monoidal.μIso e.functor x y).symm)
        (Functor.Monoidal.εIso e.functor).symm, h.dimension,
      fusionGlobalFPDim_equivalence ℂ e]

variable [BraidedCategory C] [BraidedCategory D] [e.inverse.Braided] (t : BraidingTwist C)

omit [e.functor.Linear ℂ] in
theorem model_twist (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) :
    (pulledTwist e.inverse t).θ.hom.app (⨁ modelColors F e σ) =
      𝟙 (⨁ modelColors F e σ) :=
  pulledTwist_trivial e.inverse t ht
    (e.inverse.mapIso (modelSumIso F e σ) ≪≫ (e.unitIso.app _).symm)

end CatLib.Frobenius.FullFiber
