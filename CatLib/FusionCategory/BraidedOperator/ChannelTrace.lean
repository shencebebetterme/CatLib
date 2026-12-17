/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:06:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialClosure

/-! # Trace of channels on overlapping tensor factors

When the common strand is simple, the partial closure of the last two
strands is scalar. The trace of a product of operators supported on
adjacent pairs therefore factors after multiplication by the dimension
of the common strand.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory MonoidalLinear FusionCenter Frobenius.Alexander
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  (r : RibbonStructure C) {U V Y : C}

private theorem cyclic {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    ribbonTrace ℂ r A (f ≫ g) = ribbonTrace ℂ r B (g ≫ f) :=
  congrArg (TensorCategory.unitEndEquiv C ℂ).symm (r.trace_cyclic f g)

/-- The partial trace formula for two adjacent pairs. -/
theorem channel_trace [Simple V] (Q : U ⊗ V ⟶ U ⊗ V) (P : V ⊗ Y ⟶ V ⊗ Y) :
    ribbonTrace ℂ r (U ⊗ V ⊗ Y) (((α_ U V Y).inv ≫ Q ▷ Y ≫ (α_ U V Y).hom) ≫ U ◁ P) *
      ribbonTrace ℂ r V (𝟙 _) =
    ribbonTrace ℂ r (U ⊗ V) Q * ribbonTrace ℂ r (V ⊗ Y) P := by
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id ℂ (close r P)
  rw [Category.assoc,cyclic r (α_ U V Y).inv,Category.assoc,Category.assoc,
    ← close_trace,close_pre,close_left,← hz,whiskerLeft_smul,whiskerLeft_id,Linear.comp_smul,
    Category.comp_id,map_smul,← close_trace r P,← hz,map_smul]
  simp only [smul_eq_mul]
  ring

/-- Diagonal coefficients of an operator in a decomposition of the
second channel can be summed without choosing a basis of the first. -/
theorem channel_trace_sum [Simple V] (Q : U ⊗ V ⟶ U ⊗ V) (P : V ⊗ Y ⟶ V ⊗ Y)
    {ι : Type*} [Fintype ι] (T : ι → C)
    (j : ∀ a, T a ⟶ U ⊗ V ⊗ Y) (p : ∀ a, U ⊗ V ⊗ Y ⟶ T a) (m : ι → ℂ)
    (decomp : ∑ a, p a ≫ j a = U ◁ P)
    (coord : ∀ a, m a • 𝟙 (T a) = j a ≫
      ((α_ U V Y).inv ≫ Q ▷ Y ≫ (α_ U V Y).hom) ≫ p a) :
    (∑ a, ribbonTrace ℂ r (T a) (𝟙 _) * m a) * ribbonTrace ℂ r V (𝟙 _) =
    ribbonTrace ℂ r (U ⊗ V) Q * ribbonTrace ℂ r (V ⊗ Y) P := by
  rw [← channel_trace,← decomp,Preadditive.comp_sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,coord,cyclic r (j a),Category.assoc]

end CatLib.BraidedOperator
