/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:59:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Configuration
public import CatLib.FusionCategory.Frobenius.SphereGeometry
public import CatLib.FusionCategory.Frobenius.BraidDeterminant
public import CatLib.FusionCategory.Frobenius.Proposition41

/-! # From vanishing on the twist quotient to the integral spectrum -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r


theorem block_rigid (h : Subsingleton (H1 (coefficients M r w))) :
    Parabolic (twists (stabilizer w))
      (Rep.of (Representation.linHom (firstAction F w) (firstAction F w))) := by
  have rigid : Parabolic (twists (stabilizer w))
      (TwistQuotient.inflate (coefficients M r w)) := parabolic_of_vanishing M r w h
  let e := dualDisk M w
  refine rigid.retract e.toLinearMap e.symm.toLinearMap
    (dual_action M r w) ?_ e.symm_apply_apply
  intro g y
  apply e.injective
  change e (e.symm ((coefficients M r w).ρ (projection N _ g) y)) =
    e ((blockEquiv (firstAction F w) g).conj (e.symm y))
  rw [e.apply_symm_apply,dual_action M r w,e.apply_symm_apply]

theorem block_integral (eg : ConfigurationIntegrality)
    (h : Subsingleton (H1 (coefficients M r w)))
    (ss : Representation.IsSemisimpleRepresentation (firstAction F w))
    (g : stabilizer w) (x : ℂ) (hx : Module.End.HasEigenvalue (firstAction F w g) x) :
    IsIntegral ℤ x := by
  refine integral_of_parabolic eg (firstAction F w) ss ?_ ?_ (block_rigid M r w h) g hx
  · intro A
    exact finite_determinant_subspace r F w (𝟙_ M) A.toRepresentation
      A.toSubmodule.subtype A.toSubmodule.subtype_injective (fun _ _ => rfl)
  · exact fun b hb => ⟨N,ribbonTwistLevel_pos r,colored_twist_period r F w (𝟙_ M) b hb⟩

def HighSemisimple : Prop :=
  ∃ m : ℕ, ∀ (n : ℕ) (w : Fin n → SimpleClass M),
    (∀ i, m ≤ content w i) → Representation.IsSemisimpleRepresentation (firstAction F w)

theorem high_characters (eg : ConfigurationIntegrality) (h : HighVanishing M r)
    (ss : HighSemisimple M) : HighPureCharacters F := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨k,hk⟩ := ss
  refine ⟨max m k,?_⟩
  intro n w hw g _
  have h₁ := hm n w fun i => (le_max_left _ _).trans (hw i)
  have h₂ := hk n w fun i => (le_max_right _ _).trans (hw i)
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues
    _ (block_integral M r w eg h₁ h₂ g) 1

end CatLib.Frobenius.Sphere
