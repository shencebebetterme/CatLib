/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.Ribbon.Laws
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

/-- Bundle the invertible tensor with the universal R-matrix predicate (§8.3.1).
Bijectivity of the antipode is a consequence, even in infinite dimension. -/
structure QuasitriangularStructure where
  /-- The R-matrix as a unit in the tensor-square algebra. -/
  R : (H ⊗[k] H)ˣ
  /-- The hexagons and the intertwining law. -/
  universalRMatrix : Hopf.IsUniversalRMatrix k R.val

namespace QuasitriangularStructure

variable {k H}

theorem antipode_bijective (q : QuasitriangularStructure k H) : HasBijectiveAntipode k H :=
  q.universalRMatrix.antipode_bijective

/-- Bundle a universal R-matrix without changing the underlying tensor. -/
def ofUniversalRMatrix {R : H ⊗[k] H} (h : Hopf.IsUniversalRMatrix k R) :
    QuasitriangularStructure k H :=
  ⟨h.isUnit.unit, h⟩

@[simp] theorem ofUniversalRMatrix_val {R : H ⊗[k] H} (h : Hopf.IsUniversalRMatrix k R) :
    (ofUniversalRMatrix h).R.val = R := rfl

theorem exists_of_universalRMatrix {R : H ⊗[k] H} (h : Hopf.IsUniversalRMatrix k R) :
    ∃ q : QuasitriangularStructure k H, q.R.val = R :=
  ⟨ofUniversalRMatrix h, rfl⟩

@[ext] theorem ext_val {p q : QuasitriangularStructure k H} (h : p.R.val = q.R.val) : p = q := by
  cases p
  cases q
  cases Units.ext h
  rfl

@[simp] theorem ofUniversalRMatrix_universalRMatrix (q : QuasitriangularStructure k H) :
    ofUniversalRMatrix q.universalRMatrix = q :=
  ext_val rfl

/-- The bundled and predicate presentations classify the same tensors. -/
def universalRMatrixEquiv :
    QuasitriangularStructure k H ≃ {R : H ⊗[k] H // Hopf.IsUniversalRMatrix k R} where
  toFun q := ⟨q.R.val, q.universalRMatrix⟩
  invFun R := ofUniversalRMatrix R.2
  left_inv := ofUniversalRMatrix_universalRMatrix
  right_inv _ := Subtype.ext rfl

/-! The universal predicate associates the tensor cube to the left.
The twist and representation formulas associate it to the right. -/
section Hexagons
open Coalgebra
set_option backward.isDefEq.respectTransparency false
local notation "E" => Algebra.TensorProduct.assoc k k k H H H

private theorem assoc_leg12 (R : H ⊗[k] H) : E (Hopf.leg12 k R) = TensorLeg.firstTwo R := by
  induction R with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem assoc_leg13 (R : H ⊗[k] H) : E (Hopf.leg13 k R) = TensorLeg.outerTwo R := by
  induction R with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem assoc_leg23 (R : H ⊗[k] H) : E (Hopf.leg23 k R) = TensorLeg.lastTwo R := by
  induction R with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem comul_fst_iff (R : H ⊗[k] H) :
    (comul (R := k) (A := H)).rTensor H R = Hopf.leg13 k R * Hopf.leg23 k R ↔
    TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) R =
      TensorLeg.outerTwo R * TensorLeg.lastTwo R := by
  rw [← (E).injective.eq_iff, map_mul, assoc_leg13, assoc_leg23]
  rfl

theorem comul_snd_iff (R : H ⊗[k] H) :
    (TensorProduct.assoc k H H H).symm ((comul (R := k) (A := H)).lTensor H R) =
      Hopf.leg13 k R * Hopf.leg12 k R ↔
    TensorLeg.deltaLast (Bialgebra.comulAlgHom k H) R =
      TensorLeg.outerTwo R * TensorLeg.firstTwo R := by
  rw [← (E).injective.eq_iff, map_mul, assoc_leg13, assoc_leg12]
  change E ((E).symm _) = _ ↔ _
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- Construct a quasitriangular structure from the right-associated hexagons. -/
def ofHexagons (R : (H ⊗[k] H)ˣ)
    (first : TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) R.val =
      TensorLeg.outerTwo R.val * TensorLeg.lastTwo R.val)
    (last : TensorLeg.deltaLast (Bialgebra.comulAlgHom k H) R.val =
      TensorLeg.outerTwo R.val * TensorLeg.firstTwo R.val)
    (intertwines : ∀ h : H, Algebra.TensorProduct.comm k H H (comul h) =
      R.val * comul h * (R⁻¹).val) : QuasitriangularStructure k H where
  R := R
  universalRMatrix := {
    isUnit := R.isUnit
    comul_fst := (comul_fst_iff _).mpr first
    comul_snd := (comul_snd_iff _).mpr last
    mul_comul x := by
      change _ = Algebra.TensorProduct.comm k H H (comul x) * R.val
      rw [intertwines, mul_assoc, Units.inv_mul, mul_one] }

variable (q : QuasitriangularStructure k H)

theorem delta_first : TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) q.R.val =
    TensorLeg.outerTwo q.R.val * TensorLeg.lastTwo q.R.val :=
  (comul_fst_iff _).mp q.universalRMatrix.comul_fst

theorem delta_last : TensorLeg.deltaLast (Bialgebra.comulAlgHom k H) q.R.val =
    TensorLeg.outerTwo q.R.val * TensorLeg.firstTwo q.R.val :=
  (comul_snd_iff _).mp q.universalRMatrix.comul_snd

theorem intertwines (x : H) : Algebra.TensorProduct.comm k H H (comul x) =
    q.R.val * comul x * (q.R⁻¹).val := by
  rw [q.universalRMatrix.mul_comul, mul_assoc, Units.mul_inv, mul_one]
  rfl

end Hexagons

/-- The flipped R-matrix as a unit of the same tensor-square algebra. -/
def flipped (q : QuasitriangularStructure k H) : (H ⊗[k] H)ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H).toMonoidHom q.R

/-- A quasitriangular structure is triangular (§8.3.3) when `R⁻¹ = R₂₁`. -/
def IsTriangular (q : QuasitriangularStructure k H) : Prop :=
  q.R⁻¹ = q.flipped

theorem triangular_iff (q : QuasitriangularStructure k H) :
    q.IsTriangular ↔ Hopf.IsTriangular k q.R.val := by
  constructor
  · intro h
    refine ⟨q.universalRMatrix, ?_⟩
    change q.flipped.val * q.R.val = 1
    rw [← h, Units.inv_mul]
  · intro h
    apply Units.ext
    have e : q.flipped.val * q.R.val = 1 := h.flip_mul
    exact (one_mul _).symm.trans (by rw [← e, mul_assoc, Units.mul_inv, mul_one])

/-- For a cocommutative Hopf algebra, `1 ⊗ 1` is a universal R-matrix (§8.3.4). -/
def ofCocommutative [Coalgebra.IsCocomm k H] : QuasitriangularStructure k H :=
  ofHexagons 1 (by simp) (by simp) fun h => by
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    exact Coalgebra.comm_comul k h

/-- The universal R-matrix `1 ⊗ 1` satisfies the triangularity equation. -/
theorem ofCocommutative_isTriangular [Coalgebra.IsCocomm k H] :
    (ofCocommutative (k := k) (H := H)).IsTriangular := by
  simp [IsTriangular, flipped, ofCocommutative, ofHexagons]

/-- A ribbon element for `q` (§8.11.1), with its inverse available as a unit. -/
structure RibbonElement (q : QuasitriangularStructure k H) where
  /-- The ribbon element is invertible in `H`. -/
  v : Hˣ
  /-- The ribbon identities for the underlying element. -/
  isRibbonElement : Hopf.IsRibbonElement k q.R.val v.val

variable {q : QuasitriangularStructure k H}

theorem RibbonElement.central (r : q.RibbonElement) (h : H) : Commute r.v.val h :=
  r.isRibbonElement.central h

theorem RibbonElement.antipode_eq (r : q.RibbonElement) : HopfAlgebra.antipode k r.v.val = r.v.val :=
  r.isRibbonElement.antipode_eq

theorem RibbonElement.comul_eq (r : q.RibbonElement) :
    Coalgebra.comul r.v.val = (r.v.val ⊗ₜ[k] r.v.val) * ((q.flipped * q.R)⁻¹).val := by
  have e : Coalgebra.comul (R := k) r.v.val * (q.flipped * q.R).val = r.v.val ⊗ₜ[k] r.v.val :=
    r.isRibbonElement.comul_mul
  rw [← e, mul_assoc, Units.mul_inv, mul_one]

/-- The short EGNO axioms suffice. The counit and square laws follow from them. -/
def RibbonElement.ofLaws (v : Hˣ) (central : ∀ h : H, Commute v.val h)
    (comul_eq : Coalgebra.comul v.val = (v.val ⊗ₜ[k] v.val) * ((q.flipped * q.R)⁻¹).val)
    (antipode_eq : HopfAlgebra.antipode k v.val = v.val) : q.RibbonElement := by
  refine ⟨v, q.universalRMatrix.isRibbonElement_of_antipode_eq v.isUnit
    (fun x => (central x).eq) ?_ antipode_eq⟩
  change Coalgebra.comul (R := k) v.val * (q.flipped * q.R).val = _
  rw [comul_eq, mul_assoc, Units.inv_mul, mul_one]

def ofIsRibbonElement (q : QuasitriangularStructure k H) {v : H}
    (h : Hopf.IsRibbonElement k q.R.val v) : q.RibbonElement :=
  ⟨h.isUnit_ribbon.unit, h⟩

@[ext] theorem RibbonElement.ext_val {r s : q.RibbonElement} (h : r.v.val = s.v.val) : r = s := by
  cases r
  cases s
  congr
  exact Units.ext h

def ribbonEquiv (q : QuasitriangularStructure k H) :
    q.RibbonElement ≃ {v : H // Hopf.IsRibbonElement k q.R.val v} where
  toFun r := ⟨r.v.val, r.isRibbonElement⟩
  invFun v := q.ofIsRibbonElement v.2
  left_inv _ := RibbonElement.ext_val rfl
  right_inv _ := Subtype.ext rfl

/-- Every triangular Hopf algebra has the ribbon element `v = 1` (§8.11.3(i)). -/
def ribbonOne (q : QuasitriangularStructure k H) (h : q.IsTriangular) : q.RibbonElement := by
  refine RibbonElement.ofLaws 1 (fun _ => Commute.one_left _) ?_ (by simp)
  have : q.flipped * q.R = 1 := by rw [← h, inv_mul_cancel]
  simp [this, ← Algebra.TensorProduct.one_def]

end QuasitriangularStructure
end Hopf
end CatLib
