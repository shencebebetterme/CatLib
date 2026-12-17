/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:58:53 +08:00
-/
module

public import CatLib.FusionRing.Table.BasedRing
public import CatLib.FusionRing.CompleteCharacters
public import CatLib.Modular.VafaPeriod

/-! # The Vafa equations over the integral fusion ring

Use the basis of a commutative fusion ring and its dual basis as
weights. This yields divisibility in the ring itself, before applying
any one-dimensional character. In particular the dimension character
does not have to detect all the divisibility.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Laws
open scoped TensorProduct
open CatLib.Vafa
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n}
    (h : t.Laws u d) (sym : ∀ i j p, t i j p = t j i p)

/-- Symmetry of the structure constants makes the integral ring commutative. -/
@[instance_reducible] def commRingOfSymmetric (sym : ∀ i j p, t i j p = t j i p) : CommRing h.regularAlgebra where
  __ := (inferInstance : Ring h.regularAlgebra)
  mul_comm x y := by
    have comm (i j) : h.basis i * h.basis j = h.basis j * h.basis i := by
      rw [h.basis_mul, h.basis_mul]
      simp only [sym i j]
    rw [← h.basis.sum_repr x, ← h.basis.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [comm, smul_comm]

local notation "R" => h.regularAlgebra
local notation "b" => h.basis

/-- The Casimir element of the based ring. -/
def casimirElement : h.regularAlgebra := ∑ i, (b) (d i) * (b) i

theorem character_casimir {k : Type*} [Field k] (χ : h.regularAlgebra →+* k) :
    letI := h.commRingOfSymmetric sym
    χ h.casimirElement = h.basedRingData.characterCodegree χ := by
  let := h.commRingOfSymmetric sym
  rw [casimirElement, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_mul χ _ _).trans (mul_comm _ _)

include sym in
/-- The order of a twist divides the squared Casimir times the
corresponding basis vector, integrally. -/
theorem twistOrder_dvd_casimir_sq {G : Type*} [CommGroup G] (θ : Fin n → G)
    (vafa : Equations t θ) (m : Fin n) :
    (orderOf (θ m) : h.regularAlgebra) ∣ h.casimirElement ^ 2 * (b) m := by
  let := h.commRingOfSymmetric sym
  let := Module.Finite.of_basis h.basis
  let := Module.Free.of_basis h.basis
  have prod (i j) : (∑ r, (b) r * (t i j r : R)) = (b) i * (b) j := by
    rw [h.basis_mul]
    simp only [zsmul_eq_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  have cyc (i j r) : t i j r = t j (d r) (d i) := by
    have a := h.basedRingData.coeff_rotate j i r
    rw [h.basedRingData_coeff, h.basedRingData_coeff] at a
    exact (sym i j r).trans ((Int.natCast_inj.mp a).trans (sym _ _ _))
  have dual (j r) : (∑ i, (b) (d i) * (t i j r : R)) = (b) j * (b) (d r) := by
    simp_rw [cyc _ j r]
    exact (Equiv.sum_comp h.basedRingData.dual
      (fun i => (b) i * (t j (d r) i : R))).trans (prod j (d r))
  have ann := character_twist_tmul t (b) θ (fun i => (b) (d i)) sym prod dual vafa m
  simpa using commonPeriod_dvd (h.casimirElement ^ 2 * (b) m) (fun _ : Unit => θ m) (fun _ => ann)

end CatLib.FusionTable.Laws
