/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:26:51 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.Multiplier
public import CatLib.GroupTheory.ScalarRestriction

/-! # Detecting a scalar cohomology group of order two at a commuting pair -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {G H k : Type} [Group G] [Group H] [Field k]

variable (j : scalarCocycles G kˣ)
def ratio (a b : G) : kˣ := j.val a b / j.val b a

theorem ratio_mul {a b c : G} (ab : a*b=b*a) (ac : a*c=c*a) :
    ratio j a (b*c) = ratio j a b * ratio j a c := by
  have l (x y z : G) : j.val (x*y) z * j.val x y = j.val y z * j.val x (y*z) := law j x y z
  have e := congrArg Additive.ofMul (l a b c)
  have f := congrArg Additive.ofMul (l b c a)
  have g := congrArg Additive.ofMul (l b a c)
  rw [ab] at e
  rw [ac] at g
  apply Additive.ofMul.injective
  simp only [ratio,ofMul_div,ofMul_mul] at e f g ⊢
  linear_combination (norm := abel) g - e - f

theorem ratio_one (a : G) : ratio j a 1 = 1 := by
  have h := ratio_mul j (show a*1=1*a by simp) (show a*1=1*a by simp)
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem ratio_sign {a b : G} (ab : a*b=b*a) (bb : b*b=1) (ne : j.val a b ≠ j.val b a) :
    ratio j a b = -1 := by
  have sq : (ratio j a b : k)^2 = 1 := by
    rw [sq,← Units.val_mul,← ratio_mul j ab ab,bb,ratio_one,Units.val_one]
  exact Units.ext ((sq_eq_one_iff.mp sq).resolve_left
    (fun h => ne (div_eq_one.mp (Units.ext h))))

theorem symmetric_of_one {x y : G} (xy : x*y=y*x) (e : classes G kˣ j = 1) :
    j.val x y = j.val y x := by
  obtain ⟨s,h⟩ := (classes_one_iff j).mp e
  apply mul_right_cancel (b := s (x*y))
  rw [h,xy,h,mul_comm]

structure Detects (k : Type) [Field k] (x y : G) : Prop where
  comm : x*y=y*x
  sq : y*y=1
  trivial : ∀ j : scalarCocycles G kˣ, j.val x y = j.val y x → classes G kˣ j = 1
  witness : ∃ j : scalarCocycles G kˣ, j.val x y ≠ j.val y x

namespace Detects
variable {x y : G} (t : Detects k x y)
include t

theorem iff_one : classes G kˣ j = 1 ↔ j.val x y = j.val y x :=
  ⟨symmetric_of_one j t.comm,t.trivial j⟩

theorem eq_of_ne (u v : ScalarH2 G kˣ) (hu : u ≠ 1) (hv : v ≠ 1) : u = v := by
  obtain ⟨a,rfl⟩ := classes_surjective u
  obtain ⟨b,rfl⟩ := classes_surjective v
  have l := ratio_sign a t.comm t.sq (mt (t.trivial a) hu)
  have r := ratio_sign b t.comm t.sq (mt (t.trivial b) hv)
  rw [← div_eq_one,← map_div]
  apply t.trivial
  change a.val x y / b.val x y = a.val y x / b.val y x
  rw [← div_eq_one,div_div_div_comm]
  exact div_eq_one.mpr (l.trans r.symm)

theorem card : Nat.card (ScalarH2 G kˣ) = 2 := by
  obtain ⟨a,n⟩ := t.witness
  have ne := mt (symmetric_of_one a t.comm) n
  let f (b : Bool) : ScalarH2 G kˣ := if b then classes G kˣ a else 1
  have h : Function.Bijective f := by
    constructor
    · rintro (_|_) (_|_) <;> simp [f,ne,Ne.symm ne]
    · intro u
      by_cases e : u=1
      · exact ⟨false,e.symm⟩
      · exact ⟨true,t.eq_of_ne _ _ ne e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h)]
  simp

end Detects
end CatLib.ScalarCocycle