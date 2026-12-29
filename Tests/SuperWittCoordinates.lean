/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:22:43 +08:00
-/
import CatLib.FusionCategory.SuperWitt.FibonacciImage

/-! # Which of the explicit Witt generators survive superization? -/

noncomputable section
open CatLib CatLib.Witt
open scoped DirectSum

example (x : WittGroup ℂ) (h : x ∈ fibonacciSubgroup) :
    SuperWitt.baseChange ℂ x ∈ SuperWitt.pointedImage ↔ x = 0 :=
  SuperWitt.fibonacci_mem_pointedImage_iff h

example (b : ZMod 2) (u : OddPointedCoordinates) :
    (SuperWitt.pointedImageCoordinates (b,u)).val =
      b.val • SuperWitt.baseChange ℂ (WZW.Generation.primeLine ⟨2,Nat.prime_two⟩).val +
      SuperWitt.baseChange ℂ (pointedOddCoordinates u).val := by simp

example (m n : ℤ) :
    (SuperWitt.fibonacciImageCoordinates (m,n)).val =
      m • SuperWitt.baseChange ℂ (classOf fibonacciModel) +
        n • SuperWitt.baseChange ℂ (classOf yangLeeModel) := by simp

example {L M : List (Model ℂ)} (l : FibonacciProduct.Letters L) (m : FibonacciProduct.Letters M) :
    SuperWitt.baseChange ℂ (classOf (Model.tensorList L)) =
      SuperWitt.baseChange ℂ (classOf (Model.tensorList M)) ↔
      classOf (Model.tensorList L) = classOf (Model.tensorList M) := by
  rw [SuperWitt.fibonacci_words_eq_iff l m,FibonacciProduct.equal_iff l m]

#print axioms CatLib.SuperWitt.pointedImageCoordinates
#print axioms CatLib.SuperWitt.fibonacciImage_disjoint
#print axioms CatLib.SuperWitt.pointedFibonacciImageCoordinates
#print axioms CatLib.SuperWitt.fibonacci_words_eq_iff
