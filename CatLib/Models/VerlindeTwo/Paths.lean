/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:51:45 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorOperators
public import CatLib.Models.VerlindeTwo.Intertwining
public import CatLib.Models.VerlindeTwo.Overlap

/-! # Overlap of two paths as an intertwiner of quantum modules -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
open Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "U" => QuantumSL2 (parameter hq)

theorem inc_linear (a b c : Weight) (x : U) :
    tensorRepresentation hq a b x * inc q a b c = inc q a b c * representation hq c x := by
  apply intertwines_of_gen hq
  intro g
  rw [tensorRepresentation_gen,representation_gen,inc_intertwines hq]

theorem proj_linear (a b c : Weight) (x : U) :
    proj q a b c * tensorRepresentation hq a b x = representation hq c x * proj q a b c := by
  symm
  apply intertwines_of_gen hq
  intro g
  rw [tensorRepresentation_gen,representation_gen,proj_intertwines hq]

include hq in
theorem inc_morphism (a b c : Weight) :
    Intertwines (tensor (action q a) (action q b)) (action q c) (inc q a b c) := by
  rw [tensor_action]
  exact inc_intertwines hq a b c

include hq in
theorem proj_morphism (a b c : Weight) :
    Intertwines (action q c) (tensor (action q a) (action q b)) (proj q a b c) := by
  rw [tensor_action]
  exact fun g => (proj_intertwines hq a b c g).symm

/-- The composite from the module of highest weight d to the module
of highest weight e through the two parenthesizations. -/
def pathMatrix (q : k) (a b c d e u v : Weight) : Matrix (BasisIndex e) (BasisIndex d) k :=
  (proj q a v e * ((1 : Matrix (BasisIndex a) (BasisIndex a) k) ⊗ₖ proj q b c v)) *
    (((inc q a b u ⊗ₖ (1 : Matrix (BasisIndex c) (BasisIndex c) k)) * inc q u c d).submatrix
      (Equiv.prodAssoc _ _ _).symm id)

include hq in
theorem path_intertwines (a b c d e u v : Weight) :
    Intertwines (action q e) (action q d) (pathMatrix q a b c d e u v) :=
  ((proj_morphism hq a v e).comp ((Intertwines.id _).product (proj_morphism hq b c v))).comp
    ((((inc_morphism hq a b u).product (Intertwines.id _)).comp (inc_morphism hq u c d)).associate)

omit [CharZero k] in
theorem path_highest (a b c d u v : Weight) :
    pathMatrix q a b c d d u v 0 0 = overlap q a b c d u v := by
  simp [pathMatrix, overlap, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul]
  conv_lhs =>
    enter [2,i,2,j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm, mul_assoc]

end CatLib.VerlindeTwo
