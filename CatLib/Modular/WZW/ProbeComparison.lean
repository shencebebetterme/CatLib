/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:19 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeProduct
public import CatLib.Modular.WZW.VerlindeProduct
public import CatLib.Modular.WZW.VacuumExtensions

/-! # Comparing a closed-alcove decomposition with the Verlinde product

Each known character gives an equality of weighted sums of evaluations.
These equalities extend to arbitrary linear combinations of the probes.
Only the probes and the second tensor factor require character formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

theorem probeValue_dimension (h : t.LongestAction k) (a : Weight t k) :
    t.probeValue k a.integrableModule 0 = h.dimension a := by
  rw [probeValue_zero]
  change ((t.typeOnePivotal k).leftTrace (𝟙 a.integrableModule)).hom.val.hom.hom (1 : ℂ) =
    (h.pivotal.leftTrace (𝟙 (h.line a))).hom.hom.val.hom.hom (1 : ℂ)
  rw [t.typeOneTrace, h.trace]
  rfl

theorem probeValue_ne_zero (a : Weight t k) : t.probeValue k a.integrableModule 0 ≠ 0 := by
  rw [probeValue_dimension (t.longestAction k)]
  exact (t.longestAction k).dimension_nonzero a

/-- Known probes, evaluated also on the wall. -/
def probeSpace (t : DynkinType) (k : ℕ) : Submodule ℂ ((Fin t.rank → ℕ) → ℂ) :=
  Submodule.span ℂ {g | ∃ c : Weight t k, c.HasAlcoveCharacter ∧ g = t.probeValue k c.integrableModule}

theorem mem_probeSpace (c : Weight t k) (hc : c.HasAlcoveCharacter) :
    t.probeValue k c.integrableModule ∈ t.probeSpace k :=
  Submodule.subset_span ⟨c,hc,rfl⟩

theorem compare_probes (hk : 1 ≤ k) (a b : Weight t k) (hb : b.HasAlcoveCharacter)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    {g : (Fin t.rank → ℕ) → ℂ} (hg : g ∈ t.probeSpace k) :
    (a.qdim : ℂ) * (∑ i, t.probeValue k ((f i).closedModule hk) 0 * g (f i).val) =
      t.probeValue k a.integrableModule 0 *
        ∑ d : Weight t k, (t.verlinde k b a d * (d.qdim : ℂ)) * g d.val := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c,hc,rfl⟩ := hg
    rw [closed_probe_product hk a b c f e]
    simp_rw [t.probeValue_integrable k c, t.probeValue_integrable k b,
      fun d => c.actualCharacter_eq d hc, b.actualCharacter_eq c hb]
    rw [t.verlinde_probe_product]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ r, ← Finset.mul_sum, mul_left_comm _ r, hx]

end CatLib.WZW.DynkinType
