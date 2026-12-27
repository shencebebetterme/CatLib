/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:46:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SingleEdgePower
public import CatLib.HopfAlgebra.Quantum.VectorOrbit

/-! # A nonsimple root vector in the literal simple-power quotient of type A₂ -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra Bialgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Oscillator
open Module MinusculeOrbit
variable {k : Type*} [Field k] (q : kˣ) (ok : (q:k) ≠ (q:k)⁻¹)
    {l : ℕ} (hl : 2 < l) (hq : IsPrimitiveRoot q l)
local notation "A" => datum q ok
local notation "b" => basis (k := k)

def composite : U A := bracket (weight ((A).param 0) 1) (E A 0) (E A 1)

include hl hq

theorem unbounded : LinearIndependent k (fun m : ℕ => (project A l (composite q ok)) ^ m) := by
  let f := lift A (genOp q) (Oscillator.relations q ok)
  have pos : 0 < l := by omega
  have a (i) : f (E A i)^l = 0 := by
    simpa only [f,E,lift_gen] using (nilpotent q pos hq.pow_eq_one i).1
  have c (i) : f (F A i)^l = 0 := by
    simpa only [f,F,lift_gen] using (nilpotent q pos hq.pow_eq_one i).2
  have d (i) : f (K A i)^l = 1 := by
    simpa only [f,K,lift_gen] using toral q hq.pow_eq_one i
  let g := powerLift (B := Module.End k (Space k)) A l f a c d
  have e : quantumInteger k q 1 = 1 := by simp [quantumInteger,div_self (sub_ne_zero.mpr ok)]
  have u (m : ℕ) :
      (g (project A l (composite q ok)) ^ m) (b (0,0,0)) = b (m,0,-(m:ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',End.mul_apply,ih,powerLift_project,composite,bracket,map_sub,
        map_mul,map_smul,map_mul]
      simp [f,E,End.mul_apply,apply,down,e,sub_eq_add_neg,add_comm,
        show quantumInteger k q 0 = 0 by simp [quantumInteger]]
  apply LinearIndependent.of_comp ((LinearMap.applyₗ (b (0,0,0))).comp g.toLinearMap)
  change LinearIndependent k (fun m : ℕ => (g (project A l (composite q ok) ^ m)) (b (0,0,0)))
  simp_rw [map_pow,u]
  exact (b).linearIndependent.comp (fun m : ℕ => ((m:ℤ),0,-(m:ℤ)))
    (fun m n h => by simpa using congrArg Prod.fst h)

local notation "V" => Fin 3 → k
local notation "σ" => MinusculeOrbit.action (datum q ok) (vectorA 2)

theorem detects :
    ∃ f : SimpleQuotient A l →ₐ[k] End k (Fin 3 → k),
      f (project A l (composite q ok)^l) = 0 ∧ f (project A l (E A 0)) ≠ 0 := by
  have kill (x : End k (Fin 3 → k)) (h : x^2 = 0) : x^l = 0 := by
    rw [← Nat.sub_add_cancel (by omega : 2 ≤ l),pow_add,h,mul_zero]
  have p (i) : σ (E A i)^l = 0 := by
    rw [E,action_gen,generator]
    exact kill _ (step_sq A (vectorA 2) i (-1) (by decide))
  have m (i) : σ (F A i)^l = 0 := by
    rw [F,action_gen,generator]
    exact kill _ (step_sq A (vectorA 2) i 1 one_ne_zero)
  have t (i) : σ (K A i)^l = 1 := by
    apply (Pi.basisFun k (Fin 3)).ext
    intro x
    have u (r : ℕ) : (σ (K A i)^r) (Pi.basisFun k (Fin 3) x) =
        (weight ((A).param i) ((vectorA 2).label x i))^r • Pi.basisFun k (Fin 3) x := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ,End.mul_apply,K,action_gen,generator,diagonal_basis,map_smul]
        rw [K] at ih
        rw [action_gen,generator] at ih
        rw [ih,smul_smul,pow_succ']
    rw [u,weight,← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,
      zpow_natCast,Datum.param]
    simp [datum, Datum.typeA, CartanDatum.typeA, hq.pow_eq_one]
  have step (i : Fin 2) (x : Fin 3) :
      (vectorA 2).step k (-1) i (Pi.basisFun k (Fin 3) x) =
        if x = i.succ then Pi.basisFun k (Fin 3) i.castSucc else 0 := by
    rw [step_basis]
    fin_cases i <;> fin_cases x <;> norm_num [vectorA,MinusculeOrbit.diff,Equiv.swap_apply_def,Fin.ext_iff]
  refine ⟨powerLift (B := End k (Fin 3 → k)) A l σ p m t,?_,?_⟩
  · rw [map_pow,powerLift_project]
    apply kill
    rw [sq,composite,bracket,map_sub,map_mul,map_smul,map_mul]
    apply (Pi.basisFun k (Fin 3)).ext
    intro x
    fin_cases x <;> simp only [End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_sub,map_smul,map_zero,E,action_gen,generator,step,LinearMap.zero_apply,
      Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceAdd,Nat.reduceEqDiff,ite_true,ite_false]
    all_goals simp
  rw [powerLift_project]
  intro e
  have w := LinearMap.congr_fun e (Pi.basisFun k (Fin 3) 1)
  rw [E,action_gen,generator,step,ite_eq_left (show (1 : Fin 3) = (0 : Fin 2).succ by decide),LinearMap.zero_apply] at w
  exact (Pi.basisFun k (Fin 3)).ne_zero _ w

end Oscillator
end CatLib.QuantumGroup
