/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # Normalized twists, universal R-matrices, and ribbon elements

All three-tensors below are associated to the right. The order of multiplication
in the two coproduct identities follows EGNO (8.8).
-/

@[expose] public section
noncomputable section

namespace CatLib

open TensorProduct
variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

namespace TensorLeg

/-- Place a two-tensor in positions 1 and 2 by inserting the identity in position 3. -/
def firstTwo : T₂ →ₐ[k] T₃ :=
  Algebra.TensorProduct.map (.id k H) Algebra.TensorProduct.includeLeft

/-- Place a two-tensor in positions 1 and 3 by inserting the identity in position 2. -/
def outerTwo : T₂ →ₐ[k] T₃ :=
  Algebra.TensorProduct.map (.id k H) Algebra.TensorProduct.includeRight

/-- Place a two-tensor in positions 2 and 3 by inserting the identity in position 1. -/
def lastTwo : T₂ →ₐ[k] T₃ := Algebra.TensorProduct.includeRight

/-- Apply a coproduct `δ` in position 1, then reassociate the three tensor factors. -/
def deltaFirst (δ : H →ₐ[k] T₂) : T₂ →ₐ[k] T₃ :=
  (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
    (Algebra.TensorProduct.map δ (.id k H))

/-- Apply a coproduct `δ` in position 2. -/
def deltaLast (δ : H →ₐ[k] T₂) : T₂ →ₐ[k] T₃ :=
  Algebra.TensorProduct.map (.id k H) δ

/-- The outer legs send `a ⊗ b` to `a ⊗ (1 ⊗ b)`. -/
@[simp] theorem outerTwo_tmul (a b : H) :
    outerTwo (a ⊗ₜ[k] b) = a ⊗ₜ[k] (1 ⊗ₜ[k] b) := by simp [outerTwo]

end TensorLeg

/-- A normalized twist `J` for a quasi-bialgebra (§5.12.6). Applying its counit
on either leg gives the algebra identity. -/
structure QuasiBialgebra.Twist (Q : QuasiBialgebra k H) where
  /-- The invertible two-tensor implementing the change of coproduct. -/
  J : T₂ˣ
  /-- Normalization on the first leg. -/
  counit_left : TensorProduct.lid k H (Q.counit.toLinearMap.rTensor H J.val) = 1
  /-- Normalization on the second leg. -/
  counit_right : TensorProduct.rid k H (Q.counit.toLinearMap.lTensor H J.val) = 1

namespace QuasiBialgebra.Twist
variable {Q : QuasiBialgebra k H}

/-- The identity twist normalizes on both legs for every quasi-bialgebra. -/
def trivial (Q : QuasiBialgebra k H) : Q.Twist where
  J := 1
  counit_left := by simp [Algebra.TensorProduct.one_def]
  counit_right := by simp [Algebra.TensorProduct.one_def]

/-- EGNO's twisted coproduct sends `h` to `J⁻¹ Δ(h) J`. -/
def twistedDelta (t : Q.Twist) : H →ₐ[k] T₂ where
  toFun h := (t.J⁻¹).val * Q.delta h * t.J.val
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc]
    simp

/-- The five unit factors in the twisted associator are taken in the order of
§5.12.6, starting with `(1 ⊗ J)⁻¹`. -/
def twistedAssociator (t : Q.Twist) : T₃ˣ :=
  (Units.map TensorLeg.lastTwo.toMonoidHom t.J)⁻¹ *
    (Units.map (TensorLeg.deltaLast Q.delta).toMonoidHom t.J)⁻¹ * Q.associator *
    Units.map (TensorLeg.deltaFirst Q.delta).toMonoidHom t.J *
    Units.map TensorLeg.firstTwo.toMonoidHom t.J

/-- The identity twist returns the original coproduct. -/
@[simp] theorem trivial_twistedDelta : (trivial Q).twistedDelta = Q.delta := by
  ext h
  simp [twistedDelta, trivial]

/-- The identity twist returns the original associator. -/
@[simp] theorem trivial_twistedAssociator : (trivial Q).twistedAssociator = Q.associator := by
  simp [twistedAssociator, trivial]

end QuasiBialgebra.Twist

section Hopf

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- A quasitriangular structure on `H` (§8.3.1). The invertible universal
R-matrix satisfies the two hexagons and conjugates Δ to its opposite. The
bijective antipode records the book's convention from Definition 5.3.10. -/
structure QuasitriangularStructure where
  /-- The antipode of the underlying Mathlib Hopf algebra is bijective. -/
  antipode_bijective : HasBijectiveAntipode k H
  /-- The universal R-matrix is a unit in the tensor-square algebra. -/
  R : (H ⊗[k] H)ˣ
  /-- The first hexagon is `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
  delta_first : TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) R.val =
    TensorLeg.outerTwo R.val * TensorLeg.lastTwo R.val
  /-- The second hexagon is `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
  delta_last : TensorLeg.deltaLast (Bialgebra.comulAlgHom k H) R.val =
    TensorLeg.outerTwo R.val * TensorLeg.firstTwo R.val
  /-- The opposite coproduct is conjugate to the given one by `R`. -/
  intertwines (h : H) : Algebra.TensorProduct.comm k H H (Coalgebra.comul h) =
    R.val * Coalgebra.comul h * (R⁻¹).val

namespace QuasitriangularStructure

variable {k H}

/-- The flipped R-matrix as a unit of the same tensor-square algebra. -/
def flipped (q : QuasitriangularStructure k H) : (H ⊗[k] H)ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H).toMonoidHom q.R

/-- A quasitriangular structure is triangular (§8.3.3) when `R⁻¹ = R₂₁`. -/
def IsTriangular (q : QuasitriangularStructure k H) : Prop :=
  q.R⁻¹ = q.flipped

/-- For a cocommutative Hopf algebra, `1 ⊗ 1` is a universal R-matrix (§8.3.4). -/
def ofCocommutative [Coalgebra.IsCocomm k H] (hS : HasBijectiveAntipode k H) :
    QuasitriangularStructure k H where
  antipode_bijective := hS
  R := 1
  delta_first := by simp
  delta_last := by simp
  intertwines h := by
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    exact Coalgebra.comm_comul k h

/-- The universal R-matrix `1 ⊗ 1` satisfies the triangularity equation. -/
theorem ofCocommutative_isTriangular [Coalgebra.IsCocomm k H] (hS : HasBijectiveAntipode k H) :
    (ofCocommutative hS).IsTriangular := by simp [IsTriangular, flipped, ofCocommutative]

/-- A ribbon element for `q` (§8.11.1) is a central unit `v` fixed by the
antipode whose coproduct is `(v ⊗ v)(R₂₁ R)⁻¹`. -/
structure RibbonElement (q : QuasitriangularStructure k H) where
  /-- The ribbon element is invertible in `H`. -/
  v : Hˣ
  /-- Multiplication by `v` commutes with every algebra element. -/
  central (h : H) : Commute v.val h
  /-- Formula for the coproduct of the ribbon element. -/
  comul_eq : Coalgebra.comul v.val = (v.val ⊗ₜ[k] v.val) * ((q.flipped * q.R)⁻¹).val
  /-- The antipode fixes the ribbon element. -/
  antipode_eq : HopfAlgebra.antipode k v.val = v.val

/-- Every triangular Hopf algebra has the ribbon element `v = 1` (§8.11.3(i)). -/
def ribbonOne (q : QuasitriangularStructure k H) (h : q.IsTriangular) : q.RibbonElement where
  v := 1
  central _ := Commute.one_left _
  comul_eq := by
    have : q.flipped * q.R = 1 := by rw [← h, inv_mul_cancel]
    simp [this, ← Algebra.TensorProduct.one_def]
  antipode_eq := by simp

end QuasitriangularStructure
end Hopf
end CatLib
