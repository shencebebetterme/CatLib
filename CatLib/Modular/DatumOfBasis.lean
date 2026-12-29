/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:01:17 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import CatLib.FusionRing.BasedRingTrace

/-! # Building the integral row lattice from proposed fusion rules

An invertible matrix whose columns diagonalize a specified integral
based ring determines the entire normalized row lattice, including its
multiplication coefficients and its involution. This constructs abstract
modular data without requiring a categorical model.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
set_option backward.isDefEq.respectTransparency false

variable {I A A' K : Type*} [Ring A] [Ring A'] [Field K] (B : BasedRingData I A)

theorem BasedRingData.map_coeff (e : A ≃+* A') (i j k : I) :
    (B.map e).coeff i j k = B.coeff i j k := by
  change B.basis.repr (e.symm (e _ * e _)) _ = _
  rw [← map_mul, RingEquiv.symm_apply_apply]
  rfl

variable [Fintype I] (u : I) (S : Matrix I I K)
    (hu : B.basis u = 1) (hd : ∀ i, S u i ≠ 0)
    (hN : ∀ i j z, (∑ a, (B.coeff i j a : K) * S a z) * S u z = S i z * S j z)

namespace BasedRingData

/-- Evaluate integral virtual classes at all normalized columns. -/
def columnEvaluation : A →+* (I → K) := by
  let f : A →ₗ[ℤ] (I → K) := B.basis.constr ℤ (fun i j => S i j / S u j)
  have hb (i j) : f (B.basis i) j = S i j / S u j := by
    exact congrFun (B.basis.constr_basis ℤ (fun i j => S i j / S u j) i) j
  have hm (i j) : f (B.basis i * B.basis j) = f (B.basis i) * f (B.basis j) := by
    funext z
    rw [← B.sum_coeff_smul, map_sum, Finset.sum_apply, Pi.mul_apply, hb, hb]
    simp only [map_smul, Pi.smul_apply, hb]
    simp only [zsmul_eq_mul, ← mul_div_assoc, ← Finset.sum_div]
    field_simp [hd z]
    exact hN i j z
  refine { f.toAddMonoidHom with map_one' := ?_, map_mul' := ?_ }
  · change f 1 = 1
    rw [← hu]
    funext j
    exact (hb _ _).trans (div_self (hd _))
  · intro x y
    change f (x * y) = f x * f y
    rw [← B.basis.sum_repr x, ← B.basis.sum_repr y]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, hm]

theorem columnEvaluation_basis (i z : I) :
    B.columnEvaluation u S hu hd hN (B.basis i) z = S i z / S u z :=
  congrFun (B.basis.constr_basis ℤ (fun i j => S i j / S u j) i) z

variable [DecidableEq I] [CharZero K] (hS : IsUnit S)
include hS in
theorem columnEvaluation_injective : Function.Injective (B.columnEvaluation u S hu hd hN) := by
  let f := B.columnEvaluation u S hu hd hN
  have h (x : A) (j : I) : ((fun i => (B.basis.repr x i : K)) ᵥ* S) j = f x j * S u j := by
    change ∑ i, (B.basis.repr x i : K) * S i j = _
    conv_rhs => rw [← B.basis.sum_repr x, map_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, columnEvaluation_basis,
      mul_assoc, div_mul_cancel₀ _ (hd _)]
  intro x y he
  have eq : (fun i => (B.basis.repr x i : K)) = fun i => (B.basis.repr y i : K) := by
    apply vecMul_injective_of_isUnit hS
    funext j
    exact (h x j).trans ((congrArg (· * S u j) (congrFun he j)).trans (h y j).symm)
  apply B.basis.repr.injective
  ext i
  exact Int.cast_injective (α := K) (congrFun eq i)

/-- Identify the given based ring with the integral image of the columns. -/
def columnEquiv : A ≃+* (B.columnEvaluation u S hu hd hN).range :=
  RingEquiv.ofBijective (B.columnEvaluation u S hu hd hN).rangeRestrict
    ⟨fun _ _ h => B.columnEvaluation_injective u S hu hd hN hS (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

end BasedRingData

variable [DecidableEq I] [CharZero K] (hS : IsUnit S) (T : I → Kˣ)
    (hsym : S.IsSymm) (h₀ : S u u = 1) (hdual : ∀ i, S u (B.dual i) = S u i)
    (ht : T u = 1)
    (hc : ∃ t : Kˣ, (S * diagonal (fun i => (T i : K))) ^ 3 = (t : K) • (S ^ 2))
    (hc' : Commute (S ^ 2) (diagonal fun i => (T i : K)))

/-- Construct the full datum. The input diagonalization equations
are polynomial, with no denominators or prescribed integral lattice. -/
def ModularDatum.ofBasis : ModularDatum K I where
  vacuum := u
  S := S
  T := T
  symmetric := hsym
  dim_ne_zero := hd
  dim_vacuum := h₀
  rowRing := (B.columnEvaluation u S hu hd hN).range
  based := B.map (B.columnEquiv u S hu hd hN hS)
  basis_apply := B.columnEvaluation_basis u S hu hd hN
  dim_dual := hdual
  invertible_S := hS
  T_vacuum := ht
  cubic := hc
  commute_sq := hc'

theorem ModularDatum.ofBasis_coeff (i j k : I) :
    (ModularDatum.ofBasis B u S hu hd hN hS T hsym h₀ hdual ht hc hc').based.coeff i j k =
      B.coeff i j k :=
  B.map_coeff _ _ _ _

end CatLib
