/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:24:36 +08:00
-/
import CatLib.TensorCategory.Crossed.Gauging.Biequivalence

/-! EGNO 8.24.3 on objects, tensor functors and natural transformations. -/

open CategoryTheory Bicategory CatLib.Gauging
open scoped Pseudofunctor.StrongTrans
universe v w u

variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]

noncomputable example : CrossedClasses.{v,w} k G ≃ MarkedClasses.{v,w} k G :=
  correspondence k G

example (X : Crossed.{v,w} k G) :
    correspondence k G (Quot.mk _ X) = Quot.mk _ X.gauged := correspondence_mk k G X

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

-- These examples use arbitrary functors, without an equivalence hypothesis.
example {X Y : Crossed.{v,w} k G} (F H : X ⟶ Y) :
    Function.Bijective (fun a : F ⟶ H => (gauging k G).map₂ a) :=
  (Functor.FullyFaithful.ofFullyFaithful ((gauging k G).mapFunctor X Y)).homEquiv.bijective

example {X Y : Marked.{v,w} k G} (F : X ⟶ Y) :
    Nonempty ((ungauging k G).map F ≅ F.descend X.reduction Y.reduction) :=
  ⟨ungaugingMapIso k G F⟩

example (Y : Marked.{v,w} k G) :
    (ungauging k G).obj Y = Y.reduction.crossed := rfl

example (Y : Marked.{v,w} k G) :
    (correspondence k G).symm (Quot.mk _ Y) = Quot.mk _ ((ungauging k G).obj Y) :=
  correspondence_symm_mk k G Y

example : Nonempty (Bicategory.Equivalence (Pseudofunctor.id (Marked.{v,w} k G))
    ((ungauging k G).comp (gauging k G))) :=
  (bicategoricalCorrespondence k G).2.2.1

example : Nonempty (Bicategory.Equivalence (Pseudofunctor.id (Crossed.{v,w} k G))
    ((gauging k G).comp (ungauging k G))) :=
  (bicategoricalCorrespondence k G).2.2.2

#print axioms Crossed.equivalent_iff_equivalence
#print axioms Marked.equivalent_iff_equivalence
#print axioms Marked.mk_eq_iff
#print axioms CatLib.EquivariantObject.exists_mapTransformation
#print axioms CatLib.GaloisAlgebra.crossedBaseChange
#print axioms gauging_localEquivalence
#print axioms ungaugingMapIso
#print axioms bicategoricalCorrespondence
