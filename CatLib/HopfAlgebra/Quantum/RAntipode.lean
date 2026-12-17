/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:11:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RCounit
public import CatLib.HopfAlgebra.Coopposite

/-! # The two antipode formulas for R⁻¹

Contracting one of the legs in each hexagon with the antipode gives a
left inverse of R. In the second hexagon the coproduct order is reversed,
so the contraction is the ordinary antipode identity of the coopposite.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorProduct TensorLeg HopfAlgebra Coalgebra QuasiBialgebra
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "S" => antipode k (A := H)
local notation "Δ" => Bialgebra.comulAlgHom k H

def antipodeFirstTwo : T₃ →ₗ[k] T₂ :=
  ((contract (S) LinearMap.id).rTensor H).comp (TensorProduct.assoc k H H H).symm.toLinearMap

def inverseLastTwo (hs : HasBijectiveAntipode k H) : T₃ →ₗ[k] T₂ :=
  ((contract hs.inverse.toLinearMap LinearMap.id).comp (TensorProduct.comm k H H).toLinearMap).lTensor H

theorem antipodeFirstTwo_pair (t : H ⊗[k] H) (b : H) :
    antipodeFirstTwo (Algebra.TensorProduct.assoc k k k H H H (t ⊗ₜ[k] b)) =
      contract (S) LinearMap.id t ⊗ₜ[k] b := by
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

theorem antipodeFirstTwo_delta (t : H ⊗[k] H) :
    antipodeFirstTwo (deltaFirst (Δ) t) = (1 : H) ⊗ₜ[k] counitFirst t := by
  induction t with
  | tmul a b =>
    rw [show deltaFirst (Δ) (a ⊗ₜ[k] b) = Algebra.TensorProduct.assoc k k k H H H ((Δ) a ⊗ₜ[k] b) from rfl,
      antipodeFirstTwo_pair]
    change (contract (S) LinearMap.id (comul a)) ⊗ₜ[k] b = 1 ⊗ₜ[k] ((counit (R := k) a) • b)
    rw [show contract (S) LinearMap.id (comul a) = algebraMap k H (counit a) from
      mul_antipode_rTensor_comul_apply a, Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

theorem inverseLastTwo_delta (hs : HasBijectiveAntipode k H) (t : H ⊗[k] H) :
    inverseLastTwo hs (deltaLast (Δ) t) = counitLast t ⊗ₜ[k] (1 : H) := by
  induction t with
  | tmul a b =>
    change a ⊗ₜ[k] (contract hs.inverse.toLinearMap LinearMap.id
      (TensorProduct.comm k H H (comul b))) = (counit (R := k) b • a) ⊗ₜ[k] 1
    let := Coopposite.hopfAlgebra hs
    have hb : contract hs.inverse.toLinearMap LinearMap.id (TensorProduct.comm k H H (comul b)) =
        algebraMap k H (counit (R := k) b) :=
      mul_antipode_rTensor_comul_apply (R := k) (Coopposite.of b)
    rw [hb, Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

theorem antipodeFirstTwo_product (t w : H ⊗[k] H) :
    antipodeFirstTwo (outerTwo t * lastTwo w) = (S).rTensor H t * w := by
  induction t with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction w with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d =>
      simp [antipodeFirstTwo, lastTwo, Algebra.TensorProduct.tmul_mul_tmul]

theorem inverseLastTwo_product (hs : HasBijectiveAntipode k H) (t w : H ⊗[k] H) :
    inverseLastTwo hs (outerTwo t * firstTwo w) = hs.inverse.toLinearMap.lTensor H t * w := by
  induction t with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction w with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d =>
      simp [inverseLastTwo, firstTwo, Algebra.TensorProduct.tmul_mul_tmul]

variable (q : QuasitriangularStructure k H)

theorem antipode_first_R : (S).rTensor H q.R.val = (q.R⁻¹).val := by
  have e := congrArg (antipodeFirstTwo (k := k) (H := H)) q.delta_first
  rw [antipodeFirstTwo_delta, antipodeFirstTwo_product, q.counitFirst_R,
    ← Algebra.TensorProduct.one_def] at e
  calc _ = ((S).rTensor H q.R.val * q.R.val) * (q.R⁻¹).val := by simp [mul_assoc]
       _ = _ := by rw [← e, one_mul]

theorem inverse_last_R : q.antipode_bijective.inverse.toLinearMap.lTensor H q.R.val = (q.R⁻¹).val := by
  have e := congrArg (inverseLastTwo q.antipode_bijective) q.delta_last
  rw [inverseLastTwo_delta, inverseLastTwo_product, q.counitLast_R,
    ← Algebra.TensorProduct.one_def] at e
  calc _ = (q.antipode_bijective.inverse.toLinearMap.lTensor H q.R.val * q.R.val) * (q.R⁻¹).val := by simp [mul_assoc]
       _ = _ := by rw [← e, one_mul]

end CatLib.QuasitriangularStructure
