/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:51:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedChains
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite descent to an algebraically closed valued field

A nontrivially valued algebraically closed field realizes every finite
field diagram with valuation-ring tests from any valued extension.
There is no rank or separability condition on the extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K E L : Type*} [Field K] [Field E] [Field L]

theorem extend_valuation (e : E →+* L) (W : ValuationSubring E) :
    ∃ R : ValuationSubring L, ∀ x, e x ∈ R ↔ x ∈ W := by
  let f := e.comp W.subtype
  obtain ⟨R, hr, h⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict R.toSubring hr
  refine ⟨R, fun x => ⟨fun hx => ?_, fun hx => hr ⟨x, hx⟩⟩⟩
  rcases W.mem_or_inv_mem x with hh | hh
  · exact hh
  by_cases hz : x = 0
  · exact hz ▸ W.zero_mem
  let a : W := ⟨x⁻¹, hh⟩
  have he : IsUnit (g a) := by
    refine IsUnit.of_mul_eq_one (⟨e x, hx⟩ : R) (Subtype.ext ?_)
    change e x⁻¹ * e x = 1
    rw [← map_mul, inv_mul_cancel₀ hz, map_one]
  have hv : W.valuation x⁻¹ = 1 := (W.valuation_eq_one_iff a).mp (isUnit_of_map_unit g a he)
  rw [map_inv₀, inv_eq_one] at hv
  exact W.mem_of_valuation_le_one x hv.le

theorem Realizable.restrict {V : ValuationSubring K} {R : ValuationSubring L}
    {W : ValuationSubring E} {e : K →+* E} {f : E →+* L}
    (h : Realizable (f.comp e) V R) (hw : ∀ x, f x ∈ R ↔ x ∈ W) :
    Realizable e V W := by
  intro s
  obtain ⟨p, hp⟩ := h (s.image f)
  refine ⟨p ∘ f, fun x hx => ?_⟩
  have he := hp _ (Finset.mem_image_of_mem f hx)
  refine ⟨fun c hc => he.1 c (congrArg f hc), he.2.1.trans (hw x), fun y hy => ?_⟩
  simpa only [Function.comp_apply, map_add, map_mul] using
    he.2.2 _ (Finset.mem_image_of_mem f hy)

theorem realize [IsAlgClosed K] (e : K →+* E) (V : ValuationSubring K)
    (W : ValuationSubring E) (h : ∀ c, e c ∈ W ↔ c ∈ V) {u : K} (hu : u ∉ V) :
    Realizable e V W := by
  let f := algebraMap E (AlgebraicClosure E)
  obtain ⟨R, hr⟩ := extend_valuation f W
  let : Algebra K (AlgebraicClosure E) := (f.comp e).toAlgebra
  exact Realizable.restrict (realize_closed V R (fun c => (hr _).trans (h c)) hu) hr

end CatLib.Frobenius.ValuedDescent
