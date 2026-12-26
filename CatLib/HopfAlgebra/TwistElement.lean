/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The twist element `∑ R'' κ R'` of a quasitriangular Hopf algebra with a pivotal element `κ`.
-/
public import CatLib.HopfAlgebra.QuantumTrace.Laws
public import CatLib.HopfAlgebra.TwistForm

@[expose] public section
/-! # The twist element of a pivotal quasitriangular Hopf algebra -/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The Drinfeld element and a pivotal element -/

/-- The Drinfeld element `u` of a universal R-matrix is fixed by the square of the antipode. -/
theorem IsUniversalRMatrix.antipode_antipode_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    antipode k (antipode k (drinfeldElement k R)) = drinfeldElement k R :=
  hR.isUnit_drinfeldElement.mul_right_cancel
    (hR.antipode_antipode_mul_drinfeldElement (drinfeldElement k R))

/-- The Drinfeld element `u` of a universal R-matrix commutes with every pivotal element. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_pivotal {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    drinfeldElement k R * κ = κ * drinfeldElement k R := by
  rw [← hκ.antipode_antipode_mul, hR.antipode_antipode_drinfeldElement]

/-- The Drinfeld element `u` of a universal R-matrix commutes with the inverse `S(κ)` of every
pivotal element `κ`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_pivotal {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    drinfeldElement k R * antipode k κ = antipode k κ * drinfeldElement k R := by
  calc drinfeldElement k R * antipode k κ
      = antipode k κ * (κ * drinfeldElement k R) * antipode k κ := by
        rw [← mul_assoc, hκ.antipode_mul_cancel, one_mul]
    _ = antipode k κ * drinfeldElement k R := by
        rw [← hR.drinfeldElement_mul_pivotal hκ, mul_assoc, mul_assoc, hκ.mul_antipode_cancel,
          mul_one]

/-- `u κ⁻¹` is central, for the Drinfeld element `u` of a universal R-matrix and a pivotal
element `κ`: both `u` and `κ` implement the square of the antipode. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_pivotal_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) (x : A) :
    drinfeldElement k R * antipode k κ * x = x * (drinfeldElement k R * antipode k κ) := by
  have h1 := hR.antipode_antipode_mul_drinfeldElement x
  rw [hκ.antipode_antipode] at h1
  calc drinfeldElement k R * antipode k κ * x
      = antipode k κ * (drinfeldElement k R * x) := by
        rw [hR.drinfeldElement_mul_antipode_pivotal hκ, mul_assoc]
    _ = antipode k κ * (κ * x * antipode k κ * drinfeldElement k R) := by rw [h1]
    _ = x * (antipode k κ * drinfeldElement k R) := by
        simp only [← mul_assoc, hκ.antipode_mul_cancel, one_mul]
    _ = x * (drinfeldElement k R * antipode k κ) := by
        rw [hR.drinfeldElement_mul_antipode_pivotal hκ]

/-- `u κ⁻¹` is invertible, for the Drinfeld element `u` of a universal R-matrix and a pivotal
element `κ`. -/
theorem IsUniversalRMatrix.isUnit_drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ) :
    IsUnit (drinfeldElement k R * antipode k κ) :=
  hR.isUnit_drinfeldElement.mul (isUnit_antipode hκ.isUnit)

/-! ### From a pivotal element to a ribbon element -/

/-- **Ribbon Hopf algebras through the pivotal element**: if `R` is a universal R-matrix with
Drinfeld element `u` and `κ` is a pivotal element with `κ² S(u) = u`, then `v = u κ⁻¹` is a
ribbon element for `R`. -/
theorem IsUniversalRMatrix.isRibbonElement_of_isPivotalElem {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {κ : A} (hκ : IsPivotalElem k κ)
    (h : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) :
    IsRibbonElement k R (drinfeldElement k R * antipode k κ) := by
  have hSκ : IsGroupLikeElem k (antipode k κ) := hκ.isGroupLikeElem.antipode
  refine hR.isRibbonElement_of_antipode_eq (hR.isUnit_drinfeldElement_mul_antipode hκ)
    (hR.drinfeldElement_mul_antipode_pivotal_central hκ) ?_ ?_
  · rw [Bialgebra.comul_mul, hSκ.comul_eq_tmul_self, mul_assoc,
      ← hSκ.comul_eq_tmul_self, ← hR.comm_mul_mul_comul, ← mul_assoc,
      hR.comul_drinfeldElement_mul, hSκ.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul]
  · have h2 : antipode k (drinfeldElement k R) * antipode k κ =
        antipode k κ * antipode k (drinfeldElement k R) := by
      rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib,
        hR.drinfeldElement_mul_pivotal hκ]
    rw [antipode_mul_antidistrib, hκ.antipode_antipode_self]
    conv_rhs => rw [← h]
    rw [mul_assoc, mul_assoc, h2, ← mul_assoc κ (antipode k κ), hκ.mul_antipode_cancel, one_mul]

/-- The balancing element `g = u v⁻¹` of a ribbon element `v` satisfies `g² S(u) = u`. -/
theorem IsRibbonElement.balancingElement_mul_self_mul_antipode {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R) =
      drinfeldElement k R := by
  have hu := hv.isUnit_ribbon
  have hc := ringInverse_central hu hv.central
  have h1 : Ring.inverse v * Ring.inverse v *
      (drinfeldElement k R * antipode k (drinfeldElement k R)) = 1 := by
    rw [← hv.sq, mul_assoc, ← mul_assoc (Ring.inverse v) v, Ring.inverse_mul_cancel v hu, one_mul,
      Ring.inverse_mul_cancel v hu]
  calc balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R)
      = drinfeldElement k R * (Ring.inverse v * Ring.inverse v *
          (drinfeldElement k R * antipode k (drinfeldElement k R))) := by
        rw [balancingElement, mul_assoc (drinfeldElement k R) (Ring.inverse v),
          ← hc (drinfeldElement k R)]
        simp only [mul_assoc]
    _ = drinfeldElement k R := by rw [h1, mul_one]

/-! ### The inverse of a ribbon element -/

/-! ### The twist element -/

/-! ### The two legs of the monodromy of a factorizable R-matrix -/

end Hopf
