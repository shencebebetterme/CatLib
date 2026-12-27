/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:26:52 +08:00
-/
module

import CatLib.TensorCategory.Distinguished.QuadrupleDual

open CategoryTheory MonoidalCategory CatLib CatLib.Radford

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]
local notation "r" => rightTensorator C
local notation "l" => leftTensorator C

example : (∃ D : C, IsUnitCoverSocle D) ∧ (quadrupleDual C).IsEquivalence ∧
    ∀ D : C, IsUnitCoverSocle D → Simple D ∧
      (∀ D' : C, IsUnitCoverSocle D' → Nonempty (D ≅ D')) ∧
      ∃ hd : IsTensorInvertible D,
        (∀ E : C, ∀ [ExactPairing D E],
          ∃ i : tensorLeft D ⋙ tensorRight E ≅ quadrupleDual C,
            Nonempty (MonoidalComparison (innerTensor (powerTensor r 0) hd E) (composite r r) i)) ∧
        (∀ E : C, ∀ [ExactPairing E D],
          ∃ i : doubleLeftDual C ≅ doubleDual C ⋙ tensorLeft E ⋙ tensorRight D,
            ∃ he : IsTensorInvertible E,
              Nonempty (MonoidalComparison l (innerTensor r he D) i)) := by
  refine ⟨exists_unitCoverSocle k C, quadrupleDual_isEquivalence C, fun D h => ?_⟩
  exact ⟨h.simple k, fun _ h' => h.nonempty_iso k h', h.isTensorInvertible k,
    fun E _ => quadrupleDual_conjugation k h E, fun E _ => doubleLeftDual_conjugation k h E⟩

#print axioms CatLib.isSocle_mk_iff
#print axioms CatLib.IsDistinguishedObject.unitCoverSocle_iff
#print axioms Radford.quadrupleDual_conjugation
#print axioms Radford.doubleLeftDual_conjugation
