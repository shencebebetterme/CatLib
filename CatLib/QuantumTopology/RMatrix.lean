/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:31:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import Canon.Hopf.Quasitriangular
import Canon.RingTheory.HopfAlgebra.LarsonSweedler.Proofs

/-! # Universal R-matrices on either bracketing of the tensor cube

CatLib writes the hexagons in the right-associated tensor cube. The
quantum-topology proofs use the left-associated cube. The same unit
in the tensor square satisfies both conventions.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorProduct Coalgebra
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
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

private theorem first_iff (R : H ⊗[k] H) :
    (comul (R := k) (A := H)).rTensor H R = Hopf.leg13 k R * Hopf.leg23 k R ↔
    TensorLeg.deltaFirst (Bialgebra.comulAlgHom k H) R =
      TensorLeg.outerTwo R * TensorLeg.lastTwo R := by
  rw [← (E).injective.eq_iff, map_mul, assoc_leg13, assoc_leg23]
  rfl

private theorem last_iff (R : H ⊗[k] H) :
    (TensorProduct.assoc k H H H).symm ((comul (R := k) (A := H)).lTensor H R) =
      Hopf.leg13 k R * Hopf.leg12 k R ↔
    TensorLeg.deltaLast (Bialgebra.comulAlgHom k H) R =
      TensorLeg.outerTwo R * TensorLeg.firstTwo R := by
  rw [← (E).injective.eq_iff, map_mul, assoc_leg13, assoc_leg12]
  change E ((E).symm _) = _ ↔ _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem universalRMatrix (q : QuasitriangularStructure k H) :
    Hopf.IsUniversalRMatrix k q.R.val where
  isUnit := q.R.isUnit
  comul_fst := (first_iff _).mpr q.delta_first
  comul_snd := (last_iff _).mpr q.delta_last
  mul_comul x := by
    change _ = Algebra.TensorProduct.comm k H H (comul x) * q.R.val
    rw [q.intertwines, mul_assoc, Units.inv_mul, mul_one]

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

theorem exists_of_universalRMatrix [FiniteDimensional k H] {R : H ⊗[k] H}
    (h : Hopf.IsUniversalRMatrix k R) :
    ∃ q : QuasitriangularStructure k H, q.R.val = R := by
  refine ⟨{
    antipode_bijective := HopfAlgebra.antipode_bijective_of_finiteDimensional_proved k H
    R := h.isUnit.unit
    delta_first := (first_iff R).mp h.comul_fst
    delta_last := (last_iff R).mp h.comul_snd
    intertwines := fun x => ?_ }, rfl⟩
  rw [IsUnit.unit_spec, h.mul_comul, mul_assoc]
  have e : R * (↑h.isUnit.unit⁻¹ : H ⊗[k] H) = 1 := Units.mul_inv h.isUnit.unit
  rw [e, mul_one]
  rfl

/-- Reconstruct the CatLib structure directly on the original algebra. -/
def ofUniversalRMatrix [FiniteDimensional k H] {R : H ⊗[k] H}
    (h : Hopf.IsUniversalRMatrix k R) : QuasitriangularStructure k H :=
  (exists_of_universalRMatrix h).choose

@[simp] theorem ofUniversalRMatrix_val [FiniteDimensional k H] {R : H ⊗[k] H}
    (h : Hopf.IsUniversalRMatrix k R) : (ofUniversalRMatrix h).R.val = R :=
  (exists_of_universalRMatrix h).choose_spec

@[simp] theorem ofUniversalRMatrix_universalRMatrix [FiniteDimensional k H]
    (q : QuasitriangularStructure k H) : ofUniversalRMatrix q.universalRMatrix = q := by
  have extR (x y : QuasitriangularStructure k H) (h : x.R.val = y.R.val) : x = y := by
    cases x
    cases y
    cases Units.ext h
    rfl
  exact extR _ _ (ofUniversalRMatrix_val _)

end CatLib.QuasitriangularStructure
