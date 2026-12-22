/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:24:51 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.QuaternionAxes

/-! # Realizing every permutation of the quaternion axes -/

@[expose] public section
noncomputable section
namespace CatLib.QuaternionEight
open QuaternionGroup
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "Q" => QuaternionGroup 2
local notation "z" => (a 2 : QuaternionGroup 2)
local notation "P" => Equiv.Perm (Fin 3)

theorem pair (i j : Fin 3) (ne : i ≠ j) :
    (axis i)^4 = 1 ∧ (axis j)^2 = (axis i)^2 ∧
    MulAut.conj (axis j) (axis i) = (axis i)⁻¹ := by
  revert ne
  fin_cases i <;> fin_cases j <;> decide

theorem injective_of_axis (f : (Q) →* (Q)) (i : Fin 3) (e : f (a 1) = axis i) :
    Function.Injective f := by
  have nz : f (z) ≠ 1 := by
    rw [show (z) = (a 1 : Q)*(a 1) from rfl,map_mul,e]
    exact axis_sq _
  apply (injective_iff_map_eq_one f).mpr
  intro g h
  have t : g = 1 ∨ g = z ∨ g*g=z := by
    cases g with
    | a j | xa j => fin_cases j <;> decide
  rcases t with q|q|q
  · exact q
  · exact (nz (q ▸ h)).elim
  · exact (nz (by rw [← q,map_mul,h,one_mul])).elim

theorem perm_ext (p q : P) (u : p 0=q 0) (v : p 1=q 1) : p=q := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact u
  · exact v
  obtain ⟨i,e⟩ := q.surjective (p 2)
  fin_cases i
  · exact absurd (p.injective (u.trans e)) (by decide)
  · exact absurd (p.injective (v.trans e)) (by decide)
  · exact e.symm

theorem onto : Function.Surjective action := by
  intro p
  obtain ⟨h,s,r⟩ := pair (p 0) (p 1) (p.injective.ne (by decide))
  let f : (Q) →* (Q) := InversionPair.quaternion (n := 2) h s r
  have u : f (a 1) = axis (p 0) := pow_one _
  have v : f (xa 0) = axis (p 1) :=
    (congrArg (axis (p 1) * ·) (pow_zero (axis (p 0)))).trans (mul_one _)
  let t := MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp (injective_of_axis f _ u))
  refine ⟨t,perm_ext _ _ ?_ ?_⟩
  · change label (f (a 1)) = _
    rw [u,label_axis]
  · change label (f (xa 0)) = _
    rw [v,label_axis]

def outerEquiv : OuterAut (Q) ≃* (P) :=
  (QuotientGroup.quotientMulEquivOfEq ker_action.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective action onto)

end CatLib.QuaternionEight