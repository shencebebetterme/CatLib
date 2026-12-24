/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:46:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RMonodromyAntipode
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Factorizability and the two contractions of the monodromy tensor

The two conventions for the Drinfeld map give transpose linear maps.
Their bijectivity agrees over any field.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)

/-- Contract the first tensor leg against a functional. -/
def firstLeg : B →ₗ[k] Dual k H →ₗ[k] H :=
  dualTensorHom k (Dual k H) H ∘ₗ (Dual.eval k H).rTensor H

@[simp] theorem firstLeg_tmul (x y : H) (φ : Dual k H) :
    firstLeg (x ⊗ₜ[k] y) φ = φ x • y := rfl

theorem firstLeg_eq (t : B) (φ : Dual k H) :
    firstLeg t φ = TensorProduct.lid k H (φ.rTensor H t) := by
  induction t with
  | tmul a b => rfl
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem firstLeg_flip (t : B) (φ ψ : Dual k H) :
    ψ (firstLeg ((σ) t) φ) = φ (firstLeg t ψ) := by
  induction t with
  | tmul a b => simp [mul_comm]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem firstLeg_bijective [FiniteDimensional k H] (t : B)
    (ht : Function.Surjective (firstLeg t)) : Function.Bijective (firstLeg ((σ) t)) := by
  have inj : Function.Injective (firstLeg ((σ) t)) := by
    intro φ ψ e
    ext y
    obtain ⟨g, rfl⟩ := ht y
    rw [← firstLeg_flip, e, firstLeg_flip]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).mp inj⟩

variable (q : QuasitriangularStructure k H)

/-- The convention of FGS §5.5, evaluating on the first leg of `R₂₁ R`. -/
def drinfeldMap : Dual k H →ₗ[k] H := firstLeg (q.flipped.val * q.R.val)

def IsFactorizable : Prop := Function.Bijective q.drinfeldMap

theorem drinfeldMap_apply (φ : Dual k H) :
    q.drinfeldMap φ = TensorProduct.lid k H (φ.rTensor H (q.flipped.val * q.R.val)) :=
  firstLeg_eq _ _

theorem flipped_val : q.flipped.val = (σ) q.R.val := rfl

theorem flipped_twice : (σ) q.flipped.val = q.R.val :=
  (σ).symm_apply_apply q.R.val

theorem monodromy_flip : (σ) (q.flipped.val * q.R.val) = q.R.val * q.flipped.val := by
  rw [map_mul, q.flipped_twice, q.flipped_val]

theorem factorizable_iff [FiniteDimensional k H] :
    q.IsFactorizable ↔ Function.Bijective (firstLeg (q.R.val * q.flipped.val)) := by
  rw [← q.monodromy_flip]
  refine ⟨fun h => firstLeg_bijective _ h.2, fun h => ?_⟩
  have e := firstLeg_bijective _ h.2
  rw [show (σ) ((σ) (q.flipped.val * q.R.val)) = q.flipped.val * q.R.val from
    (σ).symm_apply_apply _] at e
  exact e

theorem antipode_inverse_leg (φ : Dual k H) :
    S (firstLeg (q.R⁻¹).val φ) = firstLeg q.R.val φ := by
  have e (t : B) : S (firstLeg ((S).rTensor H t) φ) =
      firstLeg (TensorProduct.map (S) (S) t) φ := by
    induction t with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  rw [← q.antipode_first_R, e, q.antipodes_R]

theorem counit_firstLeg (t : B) (φ : Dual k H) :
    counit (R := k) (firstLeg t φ) = φ (counitLast t) := by
  induction t with
  | tmul x y =>
    change counit (R := k) (φ x • y) = φ (counit (R := k) y • x)
    simp [mul_comm]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem counitLast_monodromy : counitLast (q.flipped.val * q.R.val) = 1 := by
  have e (t : B) : counitLast ((σ) t) = counitFirst t := by
    induction t with
    | tmul x y => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [map_mul, q.counitLast_R, q.flipped_val, e, q.counitFirst_R, one_mul]

theorem counit_drinfeldMap (φ : Dual k H) :
    counit (R := k) (q.drinfeldMap φ) = φ 1 := by
  rw [drinfeldMap, counit_firstLeg, counitLast_monodromy]

end CatLib.QuasitriangularStructure
