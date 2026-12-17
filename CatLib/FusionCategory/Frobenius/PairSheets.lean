/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:30:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeActions

/-! # The action for a pair of equal colors

The first coordinate records the position of the distinguished
strand. On the sheet where it is last, a² acts by X and b by Y.
The single relation (XY)² = 1 suffices to extend this action to
the whole braid group on the three sheets.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Sheets

variable {D : Type} (X Y : Equiv.Perm D)

private def move (s : Equiv.Perm (Fin 3)) (p : Fin 3 → Equiv.Perm D) :
    Equiv.Perm (Fin 3 × D) where
  toFun t := (s t.1, p t.1 t.2)
  invFun t := (s.symm t.1, (p (s.symm t.1)).symm t.2)
  left_inv t := by simp
  right_inv t := by simp

private def E := Y*X*Y⁻¹

private def U := move (Equiv.swap 1 2) ![Y,X,1]

private def B := move (Equiv.swap 0 1) ![E X Y,1,Y]

private theorem xe (p : (X*Y)^2 = 1) : X*E X Y = (Y^2)⁻¹ := by
  apply mul_right_cancel (b := Y^2)
  calc
    X*E X Y*Y^2 = (X*Y)^2 := by unfold E; simp only [pow_two,mul_assoc,inv_mul_cancel_left]
    _ = _ := by rw [p,inv_mul_cancel]

private theorem rel (p : (X*Y)^2 = 1) : U X Y * B X Y * U X Y = B X Y * U X Y * B X Y := by
  have d : X*E X Y*Y = Y*(X*E X Y) := by
    rw [xe X Y p]
    exact ((Commute.refl Y).pow_left 2).inv_left.eq
  have e : Y*X = E X Y*Y := by rw [E,inv_mul_cancel_right]
  apply Equiv.ext
  rintro ⟨i,t⟩
  fin_cases i
  · change (2,X (E X Y (Y t))) = (2,Y (X (E X Y t)))
    exact congrArg (fun f : Equiv.Perm D => ((2 : Fin 3), f t)) d
  · change (1,Y (X t)) = (1,E X Y (Y t))
    exact congrArg (fun f : Equiv.Perm D => ((1 : Fin 3), f t)) e
  · rfl

private theorem center (p : (X*Y)^2 = 1) : ((U X Y)^2*B X Y)^2 = 1 := by
  have h : X*E X Y*Y^2 = 1 := by rw [xe X Y p,inv_mul_cancel]
  have k : Y^2*(X*E X Y) = 1 := by rw [xe X Y p,mul_inv_cancel]
  apply Equiv.ext
  rintro ⟨i,t⟩
  fin_cases i
  · exact congrArg (fun f : Equiv.Perm D => ((0 : Fin 3), f t)) k
  · exact congrArg (fun f : Equiv.Perm D => ((1 : Fin 3), f t)) h
  · exact congrArg (fun f : Equiv.Perm D => ((2 : Fin 3), f t)) p

private theorem order {r : ℕ} (hx : X^r = 1) (hy : Y^r = 1) : U X Y ^ (2*r) = 1 := by
  have h (m : ℕ) (t : D) :
      ((U X Y ^ 2)^m) (0,t) = (0,((Y^2)^m) t) ∧
      ((U X Y ^ 2)^m) (1,t) = (1,(X^m) t) ∧
      ((U X Y ^ 2)^m) (2,t) = (2,(X^m) t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [pow_succ' _ m,Equiv.Perm.mul_apply,ih.1,ih.2.1,ih.2.2]
      exact ⟨rfl,rfl,rfl⟩
  rw [pow_mul]
  apply Equiv.ext
  rintro ⟨i,t⟩
  have a := h r t
  rw [hx,← pow_mul Y,mul_comm,pow_mul Y,hy,one_pow] at a
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2

theorem realize {r : ℕ} (hx : X^r = 1) (hy : Y^r = 1) (p : (X*Y)^2 = 1) :
    ∃ f : GroupOn 3 →* Equiv.Perm (Fin 3 × D),
      (∀ t, f (a^2) (2,t) = (2,X t)) ∧ (∀ t, f b (2,t) = (2,Y t)) ∧
      f (fullTwist 3) = 1 ∧ f a ^ (2*r) = 1 := by
  obtain ⟨f,h,k⟩ := action _ _ (rel X Y p)
  refine ⟨f,?_,?_,?_,by rw [h]; exact order X Y hx hy⟩
  · intro t; rw [map_pow,h]; rfl
  · intro t; rw [k]; rfl
  · rw [← central_square,map_pow,map_mul,map_pow,h,k]
    exact center X Y p

end Sheets

end CatLib.Frobenius.External.Three
