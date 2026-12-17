/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:54:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Gauge transformations of bialgebra twists (EGNO §5.14) -/

@[expose] public section
noncomputable section
namespace CatLib

open scoped TensorProduct
open Coalgebra

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

/-- An invertible, normalized solution of (5.30). -/
abbrev BialgebraTwist := {J : (H ⊗[k] H)ˣ // IsBialgebraTwist k J}

namespace BialgebraTwist
variable {k H} (J K L : BialgebraTwist k H)

/-- The tensor equation for the change of fiber coordinates by a unit v. -/
def GaugeBy (v : Hˣ) : Prop :=
  comul (R := k) v.val * J.val.val = K.val.val * (v.val ⊗ₜ[k] v.val)

/-- This is the displayed gauge formula on p. 115, with the inverse on both legs. -/
theorem gaugeBy_iff (v : Hˣ) :
    J.GaugeBy K v ↔ K.val.val = comul (R := k) v.val * J.val.val *
      ((v⁻¹).val ⊗ₜ[k] (v⁻¹).val) := by
  unfold GaugeBy
  constructor
  · intro h
    rw [h, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
    simp [← Algebra.TensorProduct.one_def]
  · intro h
    rw [h, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
    simp [← Algebra.TensorProduct.one_def]

/-- The unit equation is automatic for two normalized twists. -/
theorem GaugeBy.counit_eq_one {J K : BialgebraTwist k H} {v : Hˣ} (h : J.GaugeBy K v) :
    counit (R := k) v.val = 1 := by
  let f := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))
  have hΔ : f (comul (R := k) v.val) = v.val := by
    change TensorProduct.lid k H ((counit (R := k)).rTensor H (comul (R := k) v.val)) = _
    simp
  have hJ : f J.val.val = 1 := J.property.counit_left
  have hK : f K.val.val = 1 := K.property.counit_left
  have he := congrArg f h
  rw [map_mul, map_mul, hΔ, hJ, hK, mul_one, one_mul] at he
  let : Nontrivial H := ⟨0, 1, fun h => by
    have := congrArg (Bialgebra.counitAlgHom k H) h
    simp at this⟩
  apply smul_left_injective k v.ne_zero
  dsimp only
  rw [one_smul]
  exact he.symm

/-- Gauge equivalence identifies twists differing by such a change of coordinates. -/
def GaugeEquivalent := ∃ v : Hˣ, J.GaugeBy K v

instance : Setoid (BialgebraTwist k H) where
  r := GaugeEquivalent
  iseqv := by
    constructor
    · intro J
      exact ⟨1, by simp [GaugeBy, ← Algebra.TensorProduct.one_def]⟩
    · rintro J K ⟨v, h⟩
      refine ⟨v⁻¹, ?_⟩
      rw [gaugeBy_iff] at h
      unfold GaugeBy
      rw [h, ← mul_assoc, ← mul_assoc, ← Bialgebra.comul_mul]
      simp
    · rintro J K L ⟨v, hv⟩ ⟨w, hw⟩
      refine ⟨w * v, ?_⟩
      unfold GaugeBy at *
      rw [Units.val_mul, Bialgebra.comul_mul, mul_assoc, hv, ← mul_assoc, hw,
        mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

/-- The set on the algebraic side of Proposition 5.14.4. -/
abbrev Classes (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H] :=
  Quotient (inferInstance : Setoid (BialgebraTwist k H))

end BialgebraTwist
end CatLib
