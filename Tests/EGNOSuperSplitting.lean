/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:43:20 +08:00
-/
import CatLib.FusionCategory.Symmetric.SimultaneousSplitting

open CategoryTheory CatLib Limits MonoidalCategory TensorPermutation SplittingTarget
attribute [local instance] Abelian.hasFiniteBiproducts

universe v u w
variable {k : Type w} [Field k] [CharZero k] {C : SplittingTarget.{v,u} k}
    {L X : C.obj} [HasRightDual L] [HasRightDual X]

example (line : OddLine L) {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module k W] [Nontrivial W] (π : Representation k (Equiv.Perm (Fin n)) W)
    (h : ∀ Y : C.obj, ∀ t : schurPoints k π X Y, t = 0) :
    ∃ (D : SplittingTarget.{v,u} k) (e : Extension C D) (m : ℕ)
      (parity : Fin m → Bool), m < n ∧
      Nonempty (e.F.obj X ≅ ⨁ fun j => if parity j then e.F.obj L else 𝟙_ D.obj) := by
  obtain ⟨D,e,m,P,hm,q,t⟩ := split_of_zero_schurPoints (C := C) line π h
  obtain ⟨parity,r⟩ := P.super_decomposition q t
  exact ⟨D,e,m,parity,hm,r⟩

#print axioms RightModules.preservesColimitsOfShape_tensorRight
#print axioms LocalModules.abelian
#print axioms LocalModules.hasColimits
#print axioms LocalModules.finitelyPresentable_of_free
#print axioms LocalModules.preserves_tensorRight
#print axioms LocalModules.closed
#print axioms OrthogonalLines.remainder
#print axioms OrthogonalLines.IsSuper.extend
#print axioms OrthogonalLines.super_decomposition
#print axioms SplittingTarget.modules
#print axioms SplittingTarget.extendScalars
#print axioms SplittingTarget.extract_unit
#print axioms SplittingTarget.more_lines
#print axioms SplittingTarget.split_of_relation
#print axioms SplittingTarget.split_of_zero_schurPoints
#print axioms SplittingTarget.split_finite
