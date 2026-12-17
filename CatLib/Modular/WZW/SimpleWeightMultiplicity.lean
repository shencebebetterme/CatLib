/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:50:30 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeSummand

/-! # Tensoring with a module with distinct basis weights

If two coefficients can contribute to the same highest line, their
weights coincide. For a weight basis of distinct degrees this fixes
the coefficient itself. Evaluation there bounds the Hom space by one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ}
variable (hk : 1 ≤ k) (a b : Weight t k) (c : Weight t (k+1))
local notation "H" => c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule
local notation "R" => rightCoeff a.alcoveModule b.alcoveModule
def tensorTop (f : H) : (a.alcoveModule.tensor b.alcoveModule).obj.V :=
  f.hom.val.hom.hom (c.closedVector hk)
local notation "M" => tensorTop hk a b c

theorem highest_component (f : H) (hf : f ≠ 0) :
    ∃ j : b.alcoveModule.Index, c.degree = a.degree + b.alcoveModule.p.degree j ∧
      ∃ z : ℂ, z ≠ 0 ∧ R ((M) f) j = z • a.alcoveVector := by
  have ng : f.hom ≠ 0 := by
    intro h
    apply hf
    apply (typeOne (t.quantumDatum k)).ι.map_injective
    rw [Functor.map_zero]
    exact h
  let F := WeightModule.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  let : Simple (c.closedModule hk).obj := c.simple_closed_underlying hk
  have : Mono f.hom := mono_of_nonzero_from_simple ng
  have inj : Function.Injective f.hom.val.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map f.hom)).mp inferInstance
  refine a.highest_tensor_coeff (Y := b.alcoveModule) (m := c.val) ?_
  exact (c.closedVector_highest hk).map f.hom
    (fun h => (c.closedVector_highest hk).ne_zero (inj (h.trans (map_zero _).symm)))

/-- Only the weight at the given difference of highest degrees needs to be simple. -/
theorem multiplicity_of_unique_degree (hb : ∀ i j, c.degree = a.degree + b.alcoveModule.p.degree i →
    c.degree = a.degree + b.alcoveModule.p.degree j → i = j) :
    Module.finrank ℂ (H) ≤ 1 := by
  by_cases h : ∃ f : H, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    obtain ⟨ν,e,u,hu,hfu⟩ := highest_component hk a b c f hf
    have lead (g : H) (hg : g ≠ 0) :
        ∃ z : ℂ, z ≠ 0 ∧ R ((M) g) ν = z • a.alcoveVector := by
      obtain ⟨μ,hμ,hg'⟩ := highest_component hk a b c g hg
      exact hb μ ν hμ e ▸ hg'
    refine finrank_le_one f (fun g => ?_)
    by_cases hg : g = 0
    · exact ⟨0, (zero_smul _ _).trans hg.symm⟩
    obtain ⟨v,_,hgv⟩ := lead g hg
    refine ⟨v/u, sub_eq_zero.mp ?_⟩
    by_contra ne
    obtain ⟨z,hz,eq⟩ := lead _ ne
    have sub (r : ℂ) : (M) (r • f - g) = r • (M) f - (M) g := by
      let F := TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
      let x := c.closedVector hk
      change (F.map (r • f - g)).hom x = r • (F.map f).hom x - (F.map g).hom x
      rw [Functor.map_sub, Functor.map_smul, ModuleCat.hom_sub, ModuleCat.hom_smul,
        LinearMap.sub_apply, LinearMap.smul_apply]
    rw [sub, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      hfu,hgv,smul_smul,div_mul_cancel₀ _ hu,sub_self] at eq
    exact (smul_ne_zero hz a.alcoveVector_highest.ne_zero) eq.symm
  · push Not at h
    exact finrank_le_one (0 : H) (fun g => ⟨0,(zero_smul _ _).trans (h g).symm⟩)

theorem multiplicity_of_injective_degree (hb : Function.Injective b.alcoveModule.p.degree) :
    Module.finrank ℂ (H) ≤ 1 :=
  multiplicity_of_unique_degree hk a b c
    (fun _ _ hi hj => hb (add_left_cancel (hi.symm.trans hj)))

end CatLib.WZW.Weight
