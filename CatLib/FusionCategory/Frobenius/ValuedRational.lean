/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:49:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RadialPolynomial
public import CatLib.FusionCategory.Frobenius.FiniteDiagrams
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Finite valued diagrams over a transcendental generator

Choose fractions for a finite list together with its pairwise sums and
products. Specialize away from the poles. Cross multiplication and
transcendence ensure that all the required field operations survive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset Polynomial IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {x : F}

private theorem fractions (z : E⟮x⟯) :
    ∃ p q : E[X], (z : F) = aeval x p / aeval x q ∧ aeval x q ≠ 0 := by
  obtain ⟨p, q, h⟩ := (mem_adjoin_simple_iff E _).mp z.property
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp [h, hq]⟩
  exact ⟨p, q, h, hq⟩

private theorem same_fraction (hx : Transcendental E x) {p q a b : E[X]} {y : E}
    (hq : aeval x q ≠ 0) (hb : aeval x b ≠ 0)
    (hq' : eval y q ≠ 0) (hb' : eval y b ≠ 0)
    (h : aeval x p / aeval x q = aeval x a / aeval x b) :
    eval y p / eval y q = eval y a / eval y b := by
  have he : p * b = a * q := transcendental_iff_injective.mp hx
    (by rw [map_mul, map_mul]; exact (div_eq_div_iff hq hb).mp h)
  rw [div_eq_div_iff hq' hb', ← eval_mul, ← eval_mul, he]

theorem rational [IsAlgClosed E] (W : ValuationSubring F)
    {u : E} (hu : algebraMap E F u ∉ W) (hx : Transcendental E x) :
    Realizable (algebraMap E E⟮x⟯) (W.comap (algebraMap E F))
      (W.comap E⟮x⟯.val.toRingHom) := by
  intro s
  let T := s ∪ (s ×ˢ s).image (fun z => z.1 + z.2) ∪ (s ×ˢ s).image (fun z => z.1 * z.2)
  have sub {z} (hz : z ∈ s) : z ∈ T := mem_union_left _ (mem_union_left _ hz)
  choose p q he hq using fun z : E⟮x⟯ => fractions z
  let P := insert (0 : E[X]) (T.image p ∪ T.image q)
  have hp' {z} (hz : z ∈ T) : p z ∈ P :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem p hz))
  have hq' {z} (hz : z ∈ T) : q z ∈ P :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem q hz))
  obtain ⟨y, hy⟩ := polynomial_comparisons W.valuation
    (u := u) (lt_of_not_ge (mt (W.valuation_le_one_iff _).mp hu)) hx P
  have hden {z} (hz : z ∈ T) : eval y (q z) ≠ 0 := by
    have h := (hy 0 (mem_insert_self ..) _ (hq' hz)).mp
      (by rw [map_zero, map_zero]; exact lt_of_le_of_ne zero_le (W.valuation.ne_zero_iff.mpr (hq z)).symm)
    intro hn
    simp [hn] at h
  let f (z : E⟮x⟯) := eval y (p z) / eval y (q z)
  have rep {z} (hz : z ∈ T) (a b : E[X]) (hb : aeval x b ≠ 0) (hb' : eval y b ≠ 0)
      (h : (z : F) = aeval x a / aeval x b) : f z = eval y a / eval y b :=
    same_fraction hx (hq z) hb (hden hz) hb' ((he z).symm.trans h)
  refine ⟨f, fun z hz => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · rintro c rfl
    simpa using rep (sub hz) (C c) 1 (by simp) (by simp) (by simp)
  · change algebraMap E F (eval y (p z) / eval y (q z)) ∈ W ↔ (z : F) ∈ W
    rw [he z, ← W.valuation_le_one_iff, ← W.valuation_le_one_iff,
      map_div₀ (algebraMap E F), map_div₀, map_div₀,
      div_le_one₀ (lt_of_le_of_ne zero_le (W.valuation.ne_zero_iff.mpr
        (show algebraMap E F (eval y (q z)) ≠ 0 by simpa using hden (sub hz))).symm),
      div_le_one₀ (lt_of_le_of_ne zero_le (W.valuation.ne_zero_iff.mpr (hq z)).symm),
      ← not_lt, ← not_lt, hy _ (hq' (sub hz)) _ (hp' (sub hz))]
  · have hab : (z,w) ∈ s ×ˢ s := mem_product.mpr ⟨hz, hw⟩
    have h1 : aeval x (q z * q w) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hq z) (hq w)
    have h2 : eval y (q z * q w) ≠ 0 := by
      rw [eval_mul]; exact mul_ne_zero (hden (sub hz)) (hden (sub hw))
    constructor
    · have hm : z+w ∈ T := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hab))
      rw [rep hm (p z * q w + q z * p w) _ h1 h2]
      · simp only [f, eval_add, eval_mul, div_add_div _ _ (hden (sub hz)) (hden (sub hw))]
      · change (z : F) + (w : F) = _
        rw [he, he, div_add_div _ _ (hq z) (hq w), map_add, map_mul, map_mul, map_mul]
    · have hm : z*w ∈ T := mem_union_right _ (mem_image_of_mem _ hab)
      rw [rep hm (p z * p w) _ h1 h2]
      · simp only [f, eval_mul, div_mul_div_comm]
      · change (z : F) * (w : F) = _
        rw [he, he, div_mul_div_comm, map_mul, map_mul]

end CatLib.Frobenius.ValuedDescent
