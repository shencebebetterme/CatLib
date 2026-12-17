/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:29:18 +08:00
-/
import CatLib.FusionCategory.Witt.Anisotropic

/-! # A Witt class before and after condensation -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

example : AddCommGroup (WittGroup k) := inferInstance

example (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] :
    classOf (center k B) = 0 := center_zero k B

example {X Y Z : Model k} (p : Product X Y Z) :
    classOf X + classOf Y = classOf Z := p.add

variable (X : Model k) (A : X.C) [MonObj A]

example (h : IsConnectedEtaleAlgebraObject k A) :
    classOf X = classOf (X.condense A h) := condensation X A h

example (h : IsLagrangianAlgebra k A) : classOf X = 0 := zero_of_lagrangian X A h

example : ∃ Y, Reduces X Y ∧ IsCompletelyAnisotropic k Y.C ∧ classOf X = classOf Y :=
  exists_anisotropic_reduction X

#print axioms Witt.Product.factorization
#print axioms Witt.existsUnique_descend
#print axioms Witt.center_zero
#print axioms Witt.reverse_class
#print axioms Witt.condensation
#print axioms Witt.zero_of_lagrangian
#print axioms two_le_fusionFPDim_of_nontrivial_algebra
#print axioms LocalModules.four_mul_globalFPDim_le
#print axioms Witt.wellFounded_condensation
#print axioms Witt.exists_anisotropic_reduction
