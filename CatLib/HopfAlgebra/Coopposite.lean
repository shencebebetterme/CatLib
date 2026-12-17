/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:29:36 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The coopposite of a bialgebra and of a Hopf algebra

The algebra and counit are unchanged. The two factors of the coproduct
are interchanged. For an invertible antipode this has the effect of
replacing the antipode by its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Coalgebra HopfAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- A copy of `K` whose coalgebra structure has the two output factors reversed. -/
def Coopposite (K : Type*) := K

namespace Coopposite

variable {K : Type*}

/-- Regard a vector as a vector of the coopposite. -/
def of (x : K) : Coopposite K := x

/-- Return to the original vector space. -/
def uncoop (x : Coopposite K) : K := x

@[simp] theorem uncoop_of (x : K) : uncoop (of x) = x := rfl
@[simp] theorem of_uncoop (x : Coopposite K) : of (uncoop x) = x := rfl

instance [AddCommMonoid K] : AddCommMonoid (Coopposite K) := inferInstanceAs (AddCommMonoid K)
instance [AddCommGroup K] : AddCommGroup (Coopposite K) := inferInstanceAs (AddCommGroup K)
instance [Semiring K] : Semiring (Coopposite K) := inferInstanceAs (Semiring K)
instance [Ring K] : Ring (Coopposite K) := inferInstanceAs (Ring K)

instance (k : Type*) [Semiring k] [AddCommMonoid K] [Module k K] :
    Module k (Coopposite K) := inferInstanceAs (Module k K)

instance (k : Type*) [CommSemiring k] [Semiring K] [Algebra k K] :
    Algebra k (Coopposite K) := inferInstanceAs (Algebra k K)

/-- The linear identification with `K`. -/
def equiv (k K : Type*) [Semiring k] [AddCommMonoid K] [Module k K] :
    Coopposite K ≃ₗ[k] K := LinearEquiv.refl k K

@[simp] theorem equiv_apply (k : Type*) [Semiring k] [AddCommMonoid K] [Module k K]
    (x : Coopposite K) : equiv k K x = uncoop x := rfl

@[simp] theorem equiv_symm_apply (k : Type*) [Semiring k] [AddCommMonoid K] [Module k K]
    (x : K) : (equiv k K).symm x = of x := rfl

instance (k : Type*) [Semiring k] [AddCommMonoid K] [Module k K] [Module.Finite k K] :
    Module.Finite k (Coopposite K) := Module.Finite.equiv (equiv k K).symm

section Coalgebra
variable {k : Type*} [CommSemiring k] [AddCommMonoid K] [Module k K]
    {V : Type*} [AddCommMonoid V] [Module k V]

/-- Reversing all three factors turns the right coassociativity equation
into the left one, with the opposite coproduct. This works for both the
regular coaction and an arbitrary right comodule. -/
theorem reverse_coassoc_iff (ρ : V →ₗ[k] V ⊗[k] K) (Δ : K →ₗ[k] K ⊗[k] K) (x : V) :
    TensorProduct.assoc k V K K (ρ.rTensor K (ρ x)) = Δ.lTensor V (ρ x) ↔
    ((TensorProduct.comm k V K).toLinearMap ∘ₗ ρ).lTensor K (TensorProduct.comm k V K (ρ x)) =
      TensorProduct.assoc k K K V (((TensorProduct.comm k K K).toLinearMap ∘ₗ Δ).rTensor V (TensorProduct.comm k V K (ρ x))) := by
  let r := ((TensorProduct.congr (LinearEquiv.refl k V) (TensorProduct.comm k K K)).trans
    (TensorProduct.comm k V (K ⊗[k] K))).trans (TensorProduct.assoc k K K V)
  have left (t : V ⊗[k] K) :
      r (TensorProduct.assoc k V K K (ρ.rTensor K t)) =
        ((TensorProduct.comm k V K).toLinearMap ∘ₗ ρ).lTensor K (TensorProduct.comm k V K t) := by
    induction t with
    | tmul v a =>
      rw [LinearMap.rTensor_tmul, comm_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
      generalize ρ v = z
      induction z with
      | tmul w b => rfl
      | add s t hs ht => simp only [add_tmul, map_add, tmul_add, hs, ht]
    | add s t hs ht => simp only [map_add, hs, ht]
  have right (t : V ⊗[k] K) :
      r (Δ.lTensor V t) =
        TensorProduct.assoc k K K V (((TensorProduct.comm k K K).toLinearMap ∘ₗ Δ).rTensor V (TensorProduct.comm k V K t)) := by
    induction t with
    | tmul v a => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [← left, ← right, r.injective.eq_iff]

/-- Reverse the order of the outputs of comultiplication. -/
instance coalgebra [Coalgebra k K] : Coalgebra k (Coopposite K) where
  comul := (TensorProduct.comm k K K).toLinearMap ∘ₗ comul (R := k) (A := K)
  counit := counit (R := k) (A := K)
  coassoc := LinearMap.ext fun x =>
    ((reverse_coassoc_iff (comul (R := k)) (comul (R := k)) (uncoop x)).mp
      (coassoc_apply (uncoop x))).symm
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change (counit (R := k)).rTensor K (TensorProduct.comm k K K (comul (R := k) (uncoop x))) =
      (1 : k) ⊗ₜ[k] uncoop x
    rw [LinearMap.rTensor, TensorProduct.map_comm, ← LinearMap.lTensor,
      lTensor_counit_comul, comm_tmul]
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change (counit (R := k)).lTensor K (TensorProduct.comm k K K (comul (R := k) (uncoop x))) =
      uncoop x ⊗ₜ[k] (1 : k)
    rw [LinearMap.lTensor, TensorProduct.map_comm, ← LinearMap.rTensor,
      rTensor_counit_comul, comm_tmul]

variable (k) [Coalgebra k K]

@[simp] theorem counit_of (x : K) : counit (R := k) (of x) = counit (R := k) x := rfl

/-- Reading both components in the original vector space swaps the two legs. -/
theorem comul_equiv (x : Coopposite K) :
    TensorProduct.map (equiv k K).toLinearMap (equiv k K).toLinearMap (comul (R := k) x) =
      TensorProduct.comm k K K (comul (R := k) (uncoop x)) := by
  change TensorProduct.map (LinearMap.id : K →ₗ[k] K) LinearMap.id
    (TensorProduct.comm k K K (comul (R := k) (uncoop x))) = _
  simp

end Coalgebra

section Bialgebra
variable {k : Type*} [CommSemiring k] [Semiring K] [Bialgebra k K]

@[simp] theorem of_one : of (1 : K) = 1 := rfl
@[simp] theorem of_mul (x y : K) : of (x * y) = of x * of y := rfl
@[simp] theorem uncoop_one : uncoop (1 : Coopposite K) = 1 := rfl
@[simp] theorem uncoop_mul (x y : Coopposite K) : uncoop (x * y) = uncoop x * uncoop y := rfl

/-- Reversing the coproduct leaves multiplication unchanged. -/
instance bialgebra : Bialgebra k (Coopposite K) := by
  refine Bialgebra.mk' k (Coopposite K) ?_ ?_ ?_ ?_
  · exact Bialgebra.counit_one (R := k) (A := K)
  · intro x y
    exact Bialgebra.counit_mul (R := k) (uncoop x) (uncoop y)
  · change Algebra.TensorProduct.comm k K K (comul (R := k) (1 : K)) = 1
    rw [Bialgebra.comul_one, map_one]
  · intro x y
    let s := Algebra.TensorProduct.comm k K K
    change s (comul (R := k) (uncoop x * uncoop y)) =
      s (comul (R := k) (uncoop x)) * s (comul (R := k) (uncoop y))
    rw [Bialgebra.comul_mul, map_mul]

end Bialgebra

section Antipode
variable {k : Type*} [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)

/-- The inverse antipode satisfies both antipode identities for the reversed
coproduct. Applying the original antipode reduces them to its own two laws. -/
@[instance_reducible] def hopfAlgebra : HopfAlgebra k (Coopposite K) where
  antipode := h.inverse.toLinearMap
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun x => ?_
    apply h.1
    change antipode k (LinearMap.mul' k K
      (h.inverse.toLinearMap.rTensor K (TensorProduct.comm k K K (comul (R := k) (uncoop x))))) =
      antipode k (algebraMap k K (counit (R := k) (uncoop x)))
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one,
      ← Algebra.algebraMap_eq_smul_one, ← mul_antipode_rTensor_comul_apply]
    generalize comul (R := k) (uncoop x) = t
    induction t with
    | tmul a b => simp [antipode_mul_antidistrib]
    | add s t hs ht => simp only [map_add, hs, ht]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun x => ?_
    apply h.1
    change antipode k (LinearMap.mul' k K
      (h.inverse.toLinearMap.lTensor K (TensorProduct.comm k K K (comul (R := k) (uncoop x))))) =
      antipode k (algebraMap k K (counit (R := k) (uncoop x)))
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one,
      ← Algebra.algebraMap_eq_smul_one, ← mul_antipode_lTensor_comul_apply]
    generalize comul (R := k) (uncoop x) = t
    induction t with
    | tmul a b => simp [antipode_mul_antidistrib]
    | add s t hs ht => simp only [map_add, hs, ht]

theorem antipode_bijective :
    letI := hopfAlgebra h
    HasBijectiveAntipode k (Coopposite K) :=
  h.inverse.bijective

theorem antipode_of (x : K) :
    letI := hopfAlgebra h
    antipode k (of x) = of (h.inverse x) := rfl

end Antipode
end Coopposite
end CatLib
