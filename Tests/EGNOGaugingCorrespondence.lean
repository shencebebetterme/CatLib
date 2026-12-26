/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:24:36 +08:00
-/
import CatLib.TensorCategory.Crossed.GaugingCorrespondence
import CatLib.TensorCategory.Crossed.EquivalenceOperations

/-! EGNO 8.24.3 at the level of equivalence classes. -/

open CatLib.Gauging
universe v w u

variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]

noncomputable example : CrossedClasses.{v,w} k G ≃ MarkedClasses.{v,w} k G :=
  correspondence k G

example (X : Crossed.{v,w} k G) :
    correspondence k G (Quot.mk _ X) = Quot.mk _ X.gauged := rfl

example (Y : Marked.{v,w} k G) :
    Y.IsReduction ((correspondence k G).symm (Quot.mk _ Y)) :=
  isReduction_deequivariantize Y

#check correspondence
#print axioms Crossed.mk_eq_iff
#print axioms CatLib.GaloisAlgebra.isTwistedLocal_map
#print axioms CatLib.GaloisAlgebra.crossing_map
#print axioms CatLib.GaloisAlgebra.crossed_equivalence_of_baseChange
#print axioms CatLib.CrossedBraiding.CrossedEquivalence.exists_marked_equivalence
#print axioms Marked.IsReduction.congr
#print axioms equivariantize_deequivariantize
#print axioms deequivariantize_equivariantize
#print axioms correspondence
