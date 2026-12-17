/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:13:07 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Product
public import CatLib.HopfAlgebra.QuantumDouble.Canonical
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The two coproducts of the canonical tensor (EGNO 8.3.8)

The ordinary coproduct is dual to convolution. The coopposite coproduct
on the dual is dual to multiplication with the arguments reversed. These
identities give both hexagons independently of the mixed multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module WithConv Coalgebra
open scoped TensorProduct RingTheory.LinearMap Classical

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
attribute [local instance] dualCopHopfAlgebra

variable {ι : Type*} [Fintype ι] (b : Basis ι k H)

/-- The dual basis in the convolution algebra of the dual space. -/
def coordinateBasis (b : Basis ι k H) : Basis ι k D := b.dualBasis.map (WithConv.linearEquiv k _).symm

omit [FiniteDimensional k H] in
@[simp] theorem coordinateBasis_apply (i : ι) : coordinateBasis k H b i = toConv (b.coord i) := by
  simp [coordinateBasis, Basis.coe_dualBasis]

omit [FiniteDimensional k H] in
@[simp] theorem coordinateBasis_repr (f : D) (i : ι) :
    (coordinateBasis k H b).repr f i = f.ofConv (b i) := by
  simp [coordinateBasis]

omit [FiniteDimensional k H] in
/-- The coefficients of Δ(h) in a tensor basis are convolution products. -/
theorem comul_in_basis (x : H) :
    comul (R := k) x = ∑ p : ι × ι,
      ((toConv (b.coord p.1) * toConv (b.coord p.2)).ofConv x) • (b p.1 ⊗ₜ[k] b p.2) := by
  let r := ℛ k x
  rw [← (b.tensorProduct b).sum_repr (comul x)]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have cf : (b.tensorProduct b).repr (comul x) (i,j) =
      (toConv (b.coord i) * toConv (b.coord j)).ofConv x := by
    rw [← r.eq, r.convMul_apply]
    simp [mul_comm]
  rw [cf, Basis.tensorProduct_apply]

/-- In the dual tensor basis, coproduct coefficients are evaluation on a
product in the reverse order. -/
theorem dualCop_in_basis (f : D) :
    dualCopComul k H f = ∑ p : ι × ι, f.ofConv (b p.2 * b p.1) •
      (toConv (b.coord p.1) ⊗ₜ[k] toConv (b.coord p.2)) := by
  let d := coordinateBasis k H b
  have cf (x : D ⊗[k] D) (i j : ι) :
      (d.tensorProduct d).repr x (i,j) = dualPair k H x (b i ⊗ₜ[k] b j) := by
    induction x with
    | tmul a c => simp [d, mul_comm]
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, ha, hc]
  rw [← (d.tensorProduct d).sum_repr (dualCopComul k H f)]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [cf, dualCopComul_apply, Basis.tensorProduct_apply]
  simp [d]

section Image
variable {B : Type*} [Ring B] [Algebra k B]

/-- The image of the canonical unit under two algebra homomorphisms. -/
def canonicalImage (i : H →ₐ[k] B) (j : D →ₐ[k] B) : (B ⊗[k] B)ˣ :=
  Units.map (Algebra.TensorProduct.map i j).toMonoidHom (canonical k H)

theorem canonicalImage_eq_sum (i : H →ₐ[k] B) (j : WithConv (Module.Dual k H) →ₐ[k] B) :
    (canonicalImage k H i j).val = ∑ t, i (b t) ⊗ₜ[k] j (toConv (b.coord t)) := by
  change Algebra.TensorProduct.map i j (canonical k H).val = _
  rw [canonical_eq_sum k H b, map_sum]
  rfl

end Image
end CatLib.QuantumDouble
