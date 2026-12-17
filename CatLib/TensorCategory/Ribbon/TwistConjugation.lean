/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:06:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.Trace
public import Mathlib.Analysis.Complex.Basic

/-! # Conjugation of a complex ribbon trace -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- Finite order of the twists and reality of the simple dimensions exchange
the positive and inverse twist moments by complex conjugation. -/
theorem conj_twistTrace_of_real_dimensions {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [RigidCategory D] [Abelian D] [Linear ℂ D] [MonoidalPreadditive D]
    [IsFusionCategory ℂ D] [Fintype (SimpleClass D)] (r : RibbonStructure D)
    (ho : ∀ b : SimpleClass D, IsOfFinOrder (End.of (r.θ.hom.app b.rep)))
    (hreal : ∀ b : SimpleClass D, starRingEnd ℂ (ribbonTrace ℂ r b.rep (𝟙 b.rep)) =
      ribbonTrace ℂ r b.rep (𝟙 b.rep)) (Z : D) :
    starRingEnd ℂ (ribbonTrace ℂ r Z (r.θ.hom.app Z)) = ribbonTrace ℂ r Z (r.θ.inv.app Z) := by
  have hi (b : SimpleClass D) : r.θ.inv.app b.rep = starRingEnd ℂ (twistScalar ℂ r b) • 𝟙 b.rep := by
    have hf := twistScalar_isOfFinOrder ℂ r b (ho b)
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one he hm.ne')]
    apply (cancel_mono (r.θ.hom.app b.rep)).mp
    rw [Iso.inv_hom_id_app, ← twistScalar_smul_id ℂ r b, Linear.smul_comp]
    change 𝟙 b.rep = (twistScalar ℂ r b)⁻¹ • (𝟙 b.rep ≫ (twistScalar ℂ r b • 𝟙 b.rep))
    simp [smul_smul, hf.isUnit.ne_zero]
  rw [ribbonTrace_sum_simples ℂ r r.θ.hom, ribbonTrace_sum_simples ℂ r r.θ.inv, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hi, ← twistScalar_smul_id ℂ r b]
  simp [map_smul, smul_eq_mul, hreal b]

end CatLib.FusionCenter
