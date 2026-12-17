/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:47:17 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.Recoupling
public import CatLib.NumberTheory.IntegralAway

/-! # A denominator test for good reduction

Control the denominators of `F`, `G` and the inverse vacuum coefficients.
The resulting common form over a finite type subring can be reduced at
each prime outside the specified support.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules.RigidForm

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] {N : Rules I M}

/-- If all coefficients, including those of the coevaluations, lie in
`integralAway d`, then every `p ∤ d` admits a rigid specialization. -/
theorem canSpecialize_of_integralAway (P : N.RigidForm ℂ) {d p : ℕ}
    (hf : ∀ a b c e x y, P.data.F a b c e x y ∈ integralAway d)
    (hg : ∀ a b c e x y, P.data.G a b c e x y ∈ integralAway d)
    (hi : ∀ a, (P.data.F a (P.dual a) a a N.vacuum N.vacuum)⁻¹ ∈ integralAway d)
    (hp : p.Prime) (nd : ¬ p ∣ d) : P.CanSpecialize p := by
  obtain ⟨T,fg,Q,e,sub⟩ := P.exists_finiteType_model_in _ hf hg hi
  obtain ⟨L,field,fin,ch,⟨f⟩⟩ := finite_residue_of_nonunit T hp
    (nonunit_of_le_integralAway sub hp nd)
  exact ⟨T,fg,Q,L,field,fin,ch,f,e⟩

end CatLib.FusionMultiplicity.Rules.RigidForm
