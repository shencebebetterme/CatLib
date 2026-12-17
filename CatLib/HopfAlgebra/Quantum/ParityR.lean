/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:49:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Tactic.Abel

/-! # The triangular structure of a central involution

The parity R-matrix of EGNO §9.9 makes sense for any cocommutative Hopf
algebra with a central group-like involution. Writing it with orthogonal
idempotents gives each hexagon directly, with no basis or finiteness
assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.ParityR
open TensorProduct TensorLeg
variable (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A] (z : A)

/-- The projector onto the even subspace. -/
def even : A := (2 : k)⁻¹ • (1 + z)

/-- The projector onto the odd subspace. -/
def odd : A := (2 : k)⁻¹ • (1 - z)

/-- The parity tensor acts by the identity on an even first factor and
by `z` on the second factor when the first is odd. -/
def matrix : A ⊗[k] A := even k z ⊗ₜ[k] 1 + odd k z ⊗ₜ[k] z

theorem formula : matrix k z = (2 : k)⁻¹ •
    ((1 : A) ⊗ₜ[k] (1 : A) + 1 ⊗ₜ[k] z + z ⊗ₜ[k] 1 - z ⊗ₜ[k] z) := by
  rw [matrix, even, odd, ← smul_tmul', ← smul_tmul', ← smul_add, add_tmul, sub_tmul]
  congr 1
  abel

theorem swap : matrix k z = 1 ⊗ₜ[k] even k z + z ⊗ₜ[k] odd k z := by
  rw [formula, even, odd, tmul_smul, tmul_smul, ← smul_add, tmul_add, tmul_sub]
  congr 1

variable [NeZero (2 : k)]

theorem even_add_odd : even k z + odd k z = 1 := by
  rw [even, odd, ← smul_add, show 1 + z + (1 - z) = 1 + 1 by abel,
    ← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]

variable (h : z * z = 1)

include h in
theorem idempotents :
    even k z * even k z = even k z ∧ even k z * odd k z = 0 ∧
    odd k z * even k z = 0 ∧ odd k z * odd k z = odd k z := by
  have eo : even k z * odd k z = 0 := by
    rw [even, odd, smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, h,
      sub_add_sub_cancel, sub_self, smul_zero, smul_zero]
  have oe : odd k z * even k z = 0 := by
    rw [odd, even, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_add, mul_one, h,
      add_comm z, sub_self, smul_zero, smul_zero]
  refine ⟨?_, eo, oe, ?_⟩
  · simpa only [mul_add, eo, add_zero, mul_one] using congrArg (even k z * ·) (even_add_odd k z)
  · simpa only [mul_add, oe, zero_add, mul_one] using congrArg (odd k z * ·) (even_add_odd k z)

include h in
theorem square : matrix k z * matrix k z = 1 := by
  obtain ⟨ee, eo, oe, oo⟩ := idempotents k z h
  simp only [matrix, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ee, eo, oe, oo,
    zero_tmul, one_mul, h, add_zero, zero_add, ← add_tmul, even_add_odd]
  rfl

section Hopf
variable {B : Type*} [Ring B] [HopfAlgebra k B] (b : B)
    (hb : b * b = 1) (hg : IsGroupLikeElem k b)
local notation "Δ" => Bialgebra.comulAlgHom k B

include hb hg in
theorem delta_first :
    deltaFirst (Δ) (matrix k b) = outerTwo (matrix k b) * lastTwo (matrix k b) := by
  obtain ⟨ee, eo, oe, oo⟩ := idempotents k b hb
  have d : (Δ) b = b ⊗ₜ[k] b := hg.comul_eq_tmul_self
  rw [swap]
  simp only [deltaFirst, AlgHom.comp_apply, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom, map_one, d,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, outerTwo_tmul,
    lastTwo, Algebra.TensorProduct.includeRight_apply, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, ee, eo, oe, oo, tmul_zero, one_mul, mul_one,
    add_zero, zero_add]

include hb hg in
theorem delta_last :
    deltaLast (Δ) (matrix k b) = outerTwo (matrix k b) * firstTwo (matrix k b) := by
  obtain ⟨ee, eo, oe, oo⟩ := idempotents k b hb
  have d : (Δ) b = b ⊗ₜ[k] b := hg.comul_eq_tmul_self
  simp only [matrix, deltaLast, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_one, d, Algebra.TensorProduct.one_def, outerTwo_tmul, firstTwo,
    Algebra.TensorProduct.includeLeft_apply, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    ee, eo, oe, oo, zero_tmul, one_mul, mul_one, add_zero, zero_add]

omit [NeZero (2 : k)] in
/-- Centrality of the parity R-matrix in the tensor square. -/
theorem central (hc : ∀ x, Commute b x) (t : B ⊗[k] B) :
    Commute (matrix k b) t := by
  have e (x) : even k b * x = x * even k b := by
    rw [even, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, (hc x).eq]
  have o (x) : odd k b * x = x * odd k b := by
    rw [odd, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, (hc x).eq]
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => exact hx.add_right hy
  | tmul x y =>
    change _ * _ = _ * _
    rw [matrix, add_mul, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, e, o, (hc y).eq, mul_one, one_mul]

variable [Coalgebra.IsCocomm k B] (hc : ∀ x, Commute b x) (hs : HasBijectiveAntipode k B)

/-- The universal R-matrix associated with a central group-like involution. -/
def structureOfParity (hb : b * b = 1) (hg : IsGroupLikeElem k b)
    (hc : ∀ x, Commute b x) (hs : HasBijectiveAntipode k B) :
    QuasitriangularStructure k B where
  antipode_bijective := hs
  R := ⟨matrix k b, matrix k b, square k b hb, square k b hb⟩
  delta_first := delta_first k b hb hg
  delta_last := delta_last k b hb hg
  intertwines x := by
    change Algebra.TensorProduct.comm k B B (Coalgebra.comul x) =
      matrix k b * Coalgebra.comul x * matrix k b
    rw [(central k b hc _).eq, mul_assoc, square k b hb, mul_one]
    exact Coalgebra.comm_comul k x

theorem isTriangular : (structureOfParity k b hb hg hc hs).IsTriangular := by
  apply Units.ext
  change matrix k b = Algebra.TensorProduct.comm k B B (matrix k b)
  conv_lhs => rw [swap]
  rw [matrix, map_add]
  rfl

end Hopf
end CatLib.ParityR
