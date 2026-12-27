/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:31:35 +08:00
-/
import CatLib.TensorCategory.ModifiedTrace.Ribbon

/-! # A normalized trace from the two partial traces of a ribbon category -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModifiedTrace

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {k : Type*} [CommRing k] [Nontrivial k]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

-- Start with the two closures of J ⊗ J. No semisimplicity assumption is needed.
example (r : RibbonStructure C) (J : C)
    (hs : Function.Bijective fun a : k => a • 𝟙 J)
    (ha : ∀ f : J ⊗ J ⟶ J ⊗ J,
      @Pivotal.leftPartialTrace C _ _ J Jᘁ _ (TensorCategory.twistedPairing r.θ J) J J f =
      @Pivotal.rightPartialTrace C _ _ J Jᘁ _ (TensorCategory.twistedPairing r.θ J) J J f) :
    ∃! t : TraceFamily k (rightIdealOf J),
      IsRightTrace (ribbonSystem r).toRightPartialTraceSystem (rightIdealOf J) t ∧
      t ⟨J, rightIdealOf_self J⟩ (𝟙 J) = 1 := by
  obtain ⟨t, ht, hn, _, _, hu⟩ := exists_trace_of_isAmbidextrous (k := k) r J ⟨hs, ha⟩
  refine ⟨t, ⟨ht, by simpa using hn 1⟩, ?_⟩
  rintro t' ⟨ht', hn'⟩
  exact hu t' ht' fun a => by rw [map_smul, hn', smul_eq_mul, mul_one]

#print axioms IsAmbidextrous.exists_normalized
#print axioms exists_trace_of_isAmbidextrous
