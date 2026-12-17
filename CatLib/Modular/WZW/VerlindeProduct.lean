/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:11:58 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.Verlinde

/-! # Character probes on a formal Verlinde product

The dimension-weighted response of the formal product to a character
probe is determined by the individual character evaluations. For two
minuscule labels the identity uses the actual representations at every
evaluation, including those of the probing module at arbitrary labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
variable (t : DynkinType) (k : ℕ)

/-- Reciprocity is the symmetry of the Kac–Peterson matrix. -/
theorem qdim_character_symm (a c : Weight t k) :
    (a.qdim : ℂ) * t.character k c.val a = (c.qdim : ℂ) * t.character k a.val c := by
  rw [character_alcove, character_alcove, ← t.normalizedS_qdim, ← t.normalizedS_qdim,
    t.normalizedS_symmetric k c a, t.normalizedS_symmetric k c (Weight.vacuum t k),
    t.normalizedS_symmetric k a (Weight.vacuum t k)]
  field_simp [t.normalizedS_vacuum_ne_zero k a, t.normalizedS_vacuum_ne_zero k c,
    t.normalizedS_vacuum_ne_zero k (Weight.vacuum t k)]

theorem verlinde_probe_product (a b c : Weight t k) :
    ∑ d : Weight t k, (t.verlinde k b a d * (d.qdim : ℂ)) * t.character k c.val d =
      (a.qdim : ℂ) * t.character k c.val a * t.character k b.val c := by
  have he := congrFun (t.verlinde_mul k b a) c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    characterBasis_apply] at he
  calc
    _ = (c.qdim : ℂ) * ∑ d, t.verlinde k b a d * t.character k d.val c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, t.qdim_character_symm k d c, mul_left_comm]
    _ = _ := by rw [he, t.qdim_character_symm k a c]; ring

/-- The probe identity for minuscule factors uses no character
assumption on the remaining label `a` or on the outputs `d`. -/
theorem minuscule_probe_product (a b c : Weight t k)
    (hb : b.IsMinuscule) (hc : c.IsMinuscule) :
    ∑ d : Weight t k, (t.verlinde k b a d * (d.qdim : ℂ)) *
      t.probeValue k c.integrableModule d.val =
      (a.qdim : ℂ) * t.probeValue k c.integrableModule a.val *
        t.probeValue k b.integrableModule c.val := by
  simp_rw [t.probeValue_integrable k c, t.probeValue_integrable k b,
    fun d => c.actualCharacter_eq d (c.hasAlcoveCharacter_of_minuscule hc),
    b.actualCharacter_eq c (b.hasAlcoveCharacter_of_minuscule hb)]
  exact t.verlinde_probe_product k a b c

end CatLib.WZW.DynkinType
