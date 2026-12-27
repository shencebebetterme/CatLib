/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:01:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.GLVector
public import CatLib.HopfAlgebra.Quantum.JimboRMatrix
public import CatLib.HopfAlgebra.Representation.Adjacent
import Mathlib.Tactic.Module

/-! # Jimbo's crossing is a quantum general linear intertwiner

The torus acts by a scalar depending only on the unordered pair of
coordinates. Raising and lowering change a single letter by one place,
so that only pairs of letters on a simple root require a computation. -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.GL
open Hopf TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] (q : kˣ) (m : ℕ) (ok : (q:k) ≠ (q:k)⁻¹)
local notation "D" => Datum.typeA q m ok
local notation "L" => lattice q m ok
local notation "ρ" => vectorRep q m ok
local notation "τ" => tensorRep ρ ρ
local notation "R" => jimboRMatrix q (m+1)
local notation "e" => Pi.basisFun k (Fin (m+1))
local notation "u" => ((q⁻¹ : kˣ) : k)

private theorem tensorRep_toral (μ : Fin (m+1) → ℤ) (x y : Fin (m+1)) :
    τ ((L).toral μ) (e x ⊗ₜ[k] e y) =
      weight q (μ x + μ y) • (e x ⊗ₜ[k] e y) := by
  rw [tensorRep_of_isGroupLikeElem _ _ ((L).isGroupLike_toral μ), map_tmul,
    vectorRep_toral, vectorRep_toral, smul_tmul_smul, weight_add]

private theorem commute_toral (μ : Fin (m+1) → ℤ) :
    Commute R (τ ((L).toral μ)) := by
  refine ((e).tensorProduct e).ext fun ⟨x, y⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, Module.End.mul_apply, Module.End.mul_apply,
    tensorRep_toral, map_smul, jimboRMatrix_tmul]
  split_ifs <;> simp only [map_smul, map_add, tensorRep_toral, smul_add, map_zero,
    smul_zero, smul_comm (weight _ _) _, add_comm (μ y) (μ x)]

private theorem tensorRep_E (i : Fin m) (x y : Fin (m+1)) :
    τ ((L).ofRoot (E D i)) (e x ⊗ₜ[k] e y) =
      (if x = i.succ then
        (if y = i.castSucc then (q:k) else if y = i.succ then u else 1) •
          (e i.castSucc ⊗ₜ[k] e y) else 0) +
      (if y = i.succ then e x ⊗ₜ[k] e i.castSucc else 0) := by
  have h : weight q ((L).root i y) =
      if y = i.castSucc then (q:k) else if y = i.succ then u else 1 := by
    rw [root_apply]
    change weight q (MinusculeOrbit.diff y.val i.val) = _
    simp only [MinusculeOrbit.diff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp [weight]
  rw [tensorRep_of_comul_eq _ _ (((L).isSkewPrimitive_E i).comul_eq_tmul_add_tmul.trans
    (add_comm _ _)), LinearMap.add_apply, map_tmul, map_tmul, vectorRep_E, vectorRep_E,
    vectorRep_toral, h, LinearMap.id_apply]
  split_ifs <;> simp only [tmul_smul, zero_tmul, tmul_zero, smul_zero]

private theorem tensorRep_F (i : Fin m) (x y : Fin (m+1)) :
    τ ((L).ofRoot (F D i)) (e x ⊗ₜ[k] e y) =
      (if x = i.castSucc then e i.succ ⊗ₜ[k] e y else 0) +
      (if y = i.castSucc then
        (if x = i.castSucc then u else if x = i.succ then (q:k) else 1) •
          (e x ⊗ₜ[k] e i.succ) else 0) := by
  have h : weight q ((-(L).root i) x) =
      if x = i.castSucc then u else if x = i.succ then (q:k) else 1 := by
    rw [Pi.neg_apply, root_apply]
    change weight q (-MinusculeOrbit.diff x.val i.val) = _
    simp only [MinusculeOrbit.diff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp [weight]
  rw [tensorRep_apply, ((L).isSkewPrimitive_F i).comul_eq_tmul_add_tmul, add_comm (_ ⊗ₜ[k] _) _,
    map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_add,
    Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
    vectorRep_F, Module.End.one_apply, vectorRep_F, vectorRep_toral, h]
  split_ifs <;> simp only [← smul_tmul', zero_tmul, tmul_zero]

private theorem adjacent_cases (i : Fin m) (x : Fin (m+1)) :
    x = i.castSucc ∨ x = i.succ ∨
      (x ≠ i.castSucc ∧ x ≠ i.succ ∧ i.castSucc ≠ x ∧ i.succ ≠ x ∧ (x < i.castSucc ↔ x < i.succ) ∧
        (i.castSucc < x ↔ i.succ < x)) := by
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  omega

set_option maxHeartbeats 1500000 in
private theorem commute_simple (i : Fin m) :
    Commute R (τ ((L).ofRoot (E D i))) ∧ Commute R (τ ((L).ofRoot (F D i))) := by
  have hab : i.castSucc < i.succ := by simp [Fin.lt_def]
  have hq : (q:k) * u = 1 := q.mul_inv
  have hq' : u * (q:k) = 1 := q.inv_mul
  constructor <;> refine ((e).tensorProduct e).ext fun ⟨x, y⟩ => ?_
  all_goals
    rw [Module.Basis.tensorProduct_apply, Module.End.mul_apply, Module.End.mul_apply]
    rcases adjacent_cases m i x with rfl | rfl | ⟨hxa,hxb,hax,hbx,hxl,hxr⟩ <;>
      rcases adjacent_cases m i y with rfl | rfl | ⟨hya,hyb,hay,hby,hyl,hyr⟩
  all_goals
    simp only [tensorRep_E, tensorRep_F, jimboRMatrix_tmul, map_add, map_smul, map_zero,
      hab.ne, hab.ne', hab.not_gt, ↓reduceIte, one_smul, zero_add,
      add_zero, smul_zero, smul_add, sub_mul, smul_smul, *]
  all_goals try split_ifs
  all_goals
    try simp only [map_add, map_smul, map_zero, tensorRep_E, tensorRep_F, ↓reduceIte,
      hab.ne, hab.ne', one_smul, zero_add, add_zero, smul_zero, *]
  all_goals module

/-- The defining representation intertwines Jimbo's crossing. -/
theorem isRepHom_jimbo : IsRepHom τ τ R := by
  intro x
  change Commute R (τ x)
  refine (L).induction_on (p := fun a => Commute R (τ a)) x ?_
    (commute_toral q m ok) (fun i => (commute_simple q m ok i).1)
    (fun i => (commute_simple q m ok i).2) ?_ ?_
  · intro r
    rw [AlgHom.commutes]
    exact (Algebra.commutes r R).symm
  · intro a b ha hb
    rw [map_add]
    exact ha.add_right hb
  · intro a b ha hb
    rw [map_mul]
    exact ha.mul_right hb

end CatLib.QuantumGroup.GL
