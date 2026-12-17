/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:43:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistContractions

/-! # The unit that conjugates the antipode under twisting

Contract the two rearrangements of the cocycle with S ⊗ id ⊗ S and
id ⊗ S ⊗ id. This proves directly that m(S ⊗ id)J and m(id ⊗ S)J⁻¹
are mutual inverses.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBy
open TensorProduct TensorLeg QuasiBialgebra HopfAlgebra Coalgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "S" => antipode k (A := H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

abbrev leftCounit : T₂ →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap.comp ((ε).toLinearMap.rTensor H)

abbrev rightCounit : T₂ →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap.comp ((ε).toLinearMap.lTensor H)

theorem sis_delta (z w : H ⊗[k] H) :
    contractThree (S) LinearMap.id (S) (deltaFirst (Δ) z * deltaLast (Δ) w) =
      (S) (rightCounit w) * (S) (leftCounit z) := by
  induction z with
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | tmul a d =>
    induction w with
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul b c =>
      refine (contract_SIS ((Δ) a) ((Δ) c) b d).trans ?_
      rw [leftAction_comul, rightAction_comul]
      change _ = (S) ((ε) c • b) * (S) ((ε) a • d)
      simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm (counit (R := k) c)]

theorem isi_delta (z w : H ⊗[k] H) :
    contractThree LinearMap.id (S) LinearMap.id (deltaLast (Δ) z * deltaFirst (Δ) w) =
      rightCounit z * leftCounit w := by
  induction z with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction w with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul c d =>
      refine (contract_ISI ((Δ) b) ((Δ) c) a d).trans ?_
      rw [rightAction_comul, leftAction_comul]
      change _ = ((ε) b • a) * ((ε) c • d)
      simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm (counit (R := k) b)]

theorem sis_legs (z w : H ⊗[k] H) :
    contractThree (S) LinearMap.id (S) (firstTwo z * lastTwo w) =
      leftAction 1 z * rightAction 1 w := by
  induction z with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction w with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul c d =>
      simp [firstTwo, lastTwo, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

theorem isi_legs (z w : H ⊗[k] H) :
    contractThree LinearMap.id (S) LinearMap.id (lastTwo w * firstTwo z) =
      rightAction 1 z * leftAction 1 w := by
  induction z with
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    induction w with
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
    | tmul c d =>
      simp [firstTwo, lastTwo, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

theorem counit_inv {J : T₂ˣ} (hJ : IsBialgebraTwist k J) :
    leftCounit (J⁻¹).val = 1 ∧ rightCounit (J⁻¹).val = 1 := by
  obtain ⟨hl,hr⟩ := counit_legs J hJ
  constructor
  · have h : onUnits (Algebra.TensorProduct.map (ε) (AlgHom.id k H)) J⁻¹ = 1 := by
      rw [map_inv, hl, inv_one]
    change TensorProduct.lid k H _ = 1
    rw [show (ε).toLinearMap.rTensor H (J⁻¹).val = 1 from congrArg Units.val h]
    simp [Algebra.TensorProduct.one_def]
  · have h : onUnits (Algebra.TensorProduct.map (AlgHom.id k H) (ε)) J⁻¹ = 1 := by
      rw [map_inv, hr, inv_one]
    change TensorProduct.rid k H _ = 1
    rw [show (ε).toLinearMap.lTensor H (J⁻¹).val = 1 from congrArg Units.val h]
    simp [Algebra.TensorProduct.one_def]

/-- The antipode of H is conjugated by this unit to obtain the twisted antipode. -/
def antipodeUnit {J : T₂ˣ} (hJ : IsBialgebraTwist k J) : Hˣ := by
  let d := onUnits (deltaFirst (Δ)) J
  let e := onUnits (deltaLast (Δ)) J
  let a := onUnits (firstTwo (k := k) (H := H)) J
  let b := onUnits (lastTwo (k := k) (H := H)) J
  have h : d*a = e*b := Units.ext (cocycle_legs hJ)
  refine ⟨leftAction 1 J.val, rightAction 1 (J⁻¹).val, ?_, ?_⟩
  · have t : a*b⁻¹ = d⁻¹*e := by
      apply mul_left_cancel (a := d)
      calc d * (a * b⁻¹) = (d*a) * b⁻¹ := (mul_assoc ..).symm
           _ = d * (d⁻¹*e) := by rw [h]; group
    rw [← sis_legs]
    change contractThree (S) LinearMap.id (S) (a*b⁻¹).val = 1
    rw [t]
    change contractThree (S) LinearMap.id (S) (deltaFirst (Δ) (J⁻¹).val * deltaLast (Δ) J.val) = 1
    rw [sis_delta, show rightCounit J.val = 1 from hJ.counit_right, (counit_inv hJ).1]
    simp
  · have t : b*a⁻¹ = e⁻¹*d := by
      apply mul_left_cancel (a := e)
      calc e * (b * a⁻¹) = (e*b) * a⁻¹ := (mul_assoc ..).symm
           _ = e * (e⁻¹*d) := by rw [← h]; group
    rw [← isi_legs]
    change contractThree LinearMap.id (S) LinearMap.id (b*a⁻¹).val = 1
    rw [t]
    change contractThree LinearMap.id (S) LinearMap.id (deltaLast (Δ) (J⁻¹).val * deltaFirst (Δ) J.val) = 1
    rw [isi_delta, (counit_inv hJ).2, show leftCounit J.val = 1 from hJ.counit_left, one_mul]

end CatLib.TwistedBy
