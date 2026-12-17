/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:50:49 +08:00
-/
module

public import CatLib.Modular.WZW.LongestGenerators
public import CatLib.Modular.WZW.AlcoveSummand

/-! # Tensor closure from fundamental products above the level bound

Every projected alcove line is obtained as a summand of a word in the
allowed fundamental lines. Products up to total level `k` split already
in the type-one category. Thus it remains to check only the products
with one fundamental factor whose total level is strictly greater than `k`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] projectedTensorCategory Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)

local instance (priority := high) fundamentalQuotientAbelian : Abelian h.AmbientQuotient :=
  h.projectedTensorCategory.abelian

theorem fundamental_generates : h.Generates hw (t.fundamental k) :=
  h.generates_of_additive hw _ (Weight.fundamental_generates t k) Weight.retract_sum

/-- Products of total level at most `k` always have a resolution through the
labelled simples in the quotient. -/
theorem bounded_resolution (a b : Weight t k) (hs : t.level a.val + t.level b.val ≤ k) :
    Resolves (h.projectedAlcove hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b) := by
  obtain ⟨n,v,⟨e⟩⟩ := a.tensor_decomposition b hs
  have r := (Resolves.biproduct (S := Weight.integrableModule) v).of_retract (Retract.ofIso e)
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have d := Resolves.of_fullyFaithful F (h.ribbonAlcove hw)
    (h.ribbonAlcove hw a ⊗ h.ribbonAlcove hw b) r
  exact d.map h.ambientProjection

theorem bounded_support (a b : Weight t k) (hs : t.level a.val + t.level b.val ≤ k) :
    simpleSupport (h.support hw) (h.projectedAlcove hw a ⊗ h.projectedAlcove hw b) :=
  (h.bounded_resolution hw a b hs).support (h.projected_mem hw)

theorem tensorClosed_iff_above {I : Type*} (g : I → Weight t k) (hg : Weight.AdditiveGenerators g) :
    h.TensorClosed hw ↔ ∀ i a, k < t.level (g i).val + t.level a.val →
      simpleSupport (h.support hw) (h.projectedAlcove hw (g i) ⊗ h.projectedAlcove hw a) := by
  rw [h.tensorClosed_iff_generatorSteps hw g (h.generates_of_additive hw g hg Weight.retract_sum)]
  refine ⟨fun step i a _ => step i a, fun above i a => ?_⟩
  rcases lt_or_ge k (t.level (g i).val + t.level a.val) with hi | hi
  · exact above i a hi
  · exact h.bounded_support hw _ _ hi

/-- It suffices to test products with an allowed fundamental label in the
outermost `comark i` layers of the alcove. -/
theorem tensorClosed_iff_fundamental :
    h.TensorClosed hw ↔ ∀ (i : t.AllowedNode k) (a : Weight t k),
      k < t.comark i.val + t.level a.val →
      simpleSupport (h.support hw)
        (h.projectedAlcove hw (t.fundamental k i) ⊗ h.projectedAlcove hw a) := by
  rw [h.tensorClosed_iff_above hw _ (Weight.fundamental_generates t k)]
  simp only [fundamental, level_single]

end CatLib.WZW.DynkinType.LongestAction
