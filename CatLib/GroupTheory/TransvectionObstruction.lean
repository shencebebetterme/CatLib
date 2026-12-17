/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:44:15 +08:00
-/
module

public import CatLib.GroupTheory.BinarySymplectic

/-! # An obstruction from commuting symplectic transvections

A multiplicative lift of the symplectic action on the twisted group
algebra would act nontrivially on the line of a transvection's defining
vector, but trivially on every other nonzero perpendicular line.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic

structure Lift where
  j : V → V → ℂˣ
  skew (x y) : p.form x y = j y x / j x y
  u : p.symplectic → V → ℂˣ
  unit (x) : u 1 x = 1
  comp (a b x) : u (a*b) x = u a (b.val x) * u b x
  law (a x y) : u a (x*y) / (u a x * u a y) = j (a.val x) (a.val y) / j x y

namespace Lift
variable {p} (L : p.Lift)
local notation "t" => p.transvection

theorem fixed {v x y : V} (a : p.form v x = 1) (b : p.form v y = 1) :
    L.u (t v) (x*y) = L.u (t v) x * L.u (t v) y := by
  have e := L.law (t v) x y
  change _ = L.j (p.shear v x) (p.shear v y) / _ at e
  apply div_eq_one.mp
  simpa [shear,a,b] using e

theorem axis {v : V} (n : v ≠ 1) : L.u (t v) v ≠ 1 := by
  obtain ⟨x,h⟩ := p.partner n
  let y := (t v).val x
  have e : y = x*v := ite_eq_right h
  have d : (t v).val y = x := p.shear_square v x
  have a : x*y = v := by rw [e,← mul_assoc,p.square,one_mul]
  have u : L.u (t v) x * L.u (t v) y = 1 := by
    rw [mul_comm,← L.comp,p.transvection_sq,L.unit]
  have b := L.law (t v) x y
  rw [d,u,a,div_one] at b
  change L.u (t v) v = L.j y x / L.j x y at b
  rw [← L.skew,e,map_mul,p.diag,one_mul,p.sym] at b
  exact b ▸ h

theorem off_axis {v w : V} (m : w ≠ 1) (ne : w ≠ v) (h : p.form v w = 1) :
    L.u (t v) w = 1 := by
  obtain ⟨x,hx,n⟩ := p.separate m ne
  have e := congrArg (fun g => L.u g x) (p.commute h)
  rw [L.comp,L.comp,show (t v).val x = x from ite_eq_left hx,
    show (t w).val x = x*w from ite_eq_right n,L.fixed hx h,mul_comm (L.u (t w) x)] at e
  exact mul_left_cancel ((mul_right_cancel e).trans (mul_one _).symm)

end Lift

theorem no_lift [Finite V] (big : 4 < Nat.card V) : IsEmpty p.Lift := by
  constructor
  intro L
  let := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card V by omega)
  obtain ⟨v,n⟩ := exists_ne (1 : V)
  obtain ⟨w,m,ne,h⟩ := p.perpendicular big n
  have c : w*v ≠ 1 := fun e => ne (mul_right_cancel (e.trans (p.square v).symm))
  have d : w*v ≠ v := fun e => m (mul_right_cancel (e.trans (one_mul v).symm))
  have a := L.off_axis c d (show p.form v (w*v) = 1 by rw [map_mul,h,p.diag,mul_one])
  rw [L.fixed h (p.diag v),L.off_axis m ne h,one_mul] at a
  exact L.axis n a

end BinarySymplectic
end CatLib
