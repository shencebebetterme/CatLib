/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:39:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusQuotient

/-! # Values and kernel of the primitive enveloping projection -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra Bialgebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "π" => reduce D 1
local notation "Q" => Reduced D 1
local notation "Fr" => frobeniusProjection D odd hl hp
local notation "E" => quotientEnveloping D odd hl hp

theorem frobeniusProjection_apply (x : Specialized D) :
    Fr x = (E).symm (π x) := rfl

theorem frobeniusProjection_surjective : Function.Surjective Fr :=
  (E).symm.surjective.comp (reduce_surjective D 1)

@[simp] theorem frobeniusProjection_torus (i : ι) : Fr (specialize D (torus D i)) = 1 := by
  rw [frobeniusProjection_apply, reduce_one_torus, map_one]

/-- The Frobenius projection restricts to the counit on the ordinary image. -/
theorem frobeniusProjection_small {x : Specialized D} (hx : x ∈ small D) :
    Fr x = algebraMap k _ (counit (R := k) x) := by
  rw [frobeniusProjection_apply, reduce_one_small D hx]
  exact (quotientEnveloping D odd hl hp).symm.toAlgEquiv.commutes _

theorem frobeniusProjection_eq_zero (x : Specialized D) :
    Fr x = 0 ↔ x ∈ TwoSidedIdeal.span
      {y : Specialized D | y ∈ small D ∧ counit (R := k) y = 0} := by
  rw [frobeniusProjection_apply, ← periodIdeal_one, ← reduce_eq_zero,
    ← map_zero (E).symm]
  exact (E).symm.injective.eq_iff

/-- A root generator of the primitive Lie algebra, for each sign and node. -/
def periodRoot (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (s : Half) (i : ι) : quotientLie D :=
  ⟨π (dp D s i l), primitive_period D odd hl hp s i⟩

theorem frobeniusProjection_period (s : Half) (i : ι) :
    Fr (dp D s i l) = UniversalEnvelopingAlgebra.ι k (periodRoot D odd hl hp s i) := by
  rw [frobeniusProjection_apply]
  apply (E).injective
  refine (BialgEquiv.apply_symm_apply (E) _).trans ?_
  exact (primitiveEnvelopingMap_ι k Q (periodRoot D odd hl hp s i)).symm

/-- On the full integral specialization, orders not divisible by ℓ
vanish. The other orders give the ordinary divided powers. -/
theorem frobeniusProjection_dp (s : Half) (i : ι) (n : ℕ) :
    Fr (dp D s i n) = if l ∣ n then ((n/l).factorial : k)⁻¹ •
      (UniversalEnvelopingAlgebra.ι k (periodRoot D odd hl hp s i)) ^ (n/l) else 0 := by
  rw [← frobeniusProjection_period]
  simp only [frobeniusProjection_apply]
  rw [reduce_one_dp D odd hl hp _ _ n]
  split <;> simp only [map_zero, map_smul, map_pow]

end CatLib.QuantumGroup.Lusztig
