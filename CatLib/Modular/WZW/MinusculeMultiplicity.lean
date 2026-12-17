/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:11:02 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeSummand

/-! # Multiplicity at most one in a minuscule step

The leading right coefficient lies on a single highest line. The orbit
weight indexing this coefficient is unique, so evaluation on it detects
all intertwiners from the chosen simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ}
variable (hk : 1 ≤ k) (a b : Weight t k) (hb : b.IsMinuscule) (c : Weight t (k+1))
local notation "H" => c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule
local notation "M" => minusculeImage hk a b hb c
local notation "R" => rightCoeff a.alcoveModule (b.minusculeModule hb)

private theorem leading_coeff {ν : b.Orbit} (e : c.degree = a.degree + t.dynkinCoordinates ν.val)
    (f : H) (hf : f ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ R (M f) ν = z • a.alcoveVector := by
  obtain ⟨μ,hμ,u⟩ := a.highest_tensor_coeff (minusculeImage_highest hk a b hb c f hf)
  change c.degree = a.degree + t.dynkinCoordinates (μ : b.Orbit).val at hμ
  have eq : (μ : b.Orbit) = ν :=
    Subtype.ext (t.dynkinCoordinates.injective (add_left_cancel (hμ.symm.trans e)))
  subst ν
  exact u

private theorem image_combo (f g : H) (z : ℂ) :
    M (z • f - g) = z • M f - M g := by
  let w := (whiskerLeftIso a.alcoveModule (b.simpleIsoMinuscule b.realizable hb)).hom.val.hom.hom
  let F := TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  let x := c.closedVector hk
  change w ((F.map (z • f - g)).hom x) = z • w ((F.map f).hom x) - w ((F.map g).hom x)
  rw [Functor.map_sub, Functor.map_smul, ModuleCat.hom_sub, ModuleCat.hom_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]

include hb in
theorem minuscule_multiplicity : Module.finrank ℂ (H) ≤ 1 := by
  by_cases h : ∃ f : H, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    obtain ⟨ν,e⟩ := minuscule_summand hk a b hb c f hf
    obtain ⟨u,hu,hfu⟩ := leading_coeff hk a b hb c e f hf
    refine finrank_le_one f (fun g => ?_)
    by_cases hg : g = 0
    · exact ⟨0, (zero_smul _ _).trans hg.symm⟩
    obtain ⟨v,_,hgv⟩ := leading_coeff hk a b hb c e g hg
    refine ⟨v/u, sub_eq_zero.mp ?_⟩
    by_contra ne
    obtain ⟨z,hz,eq⟩ := leading_coeff hk a b hb c e _ ne
    rw [image_combo, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      hfu,hgv,smul_smul,div_mul_cancel₀ _ hu,sub_self] at eq
    exact (smul_ne_zero hz a.alcoveVector_highest.ne_zero) eq.symm
  · push Not at h
    exact finrank_le_one (0 : H) (fun g => ⟨0,(zero_smul _ _).trans (h g).symm⟩)

end CatLib.WZW.Weight
