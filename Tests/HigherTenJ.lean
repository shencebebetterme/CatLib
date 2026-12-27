/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:09:00 +08:00
-/
import CatLib.TwoCategory.StateSum.TenJ.Examples

/-! # Client checks for oriented 10j symbols and the closed 10j action -/

noncomputable section
open CategoryTheory Bicategory CatLib CatLib.TwoCategory Gray StateSum StateSum.TenJ
open scoped TensorProduct
universe w v u t

section
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G)

example (a : s.q0123.Pos) (b : s.q0134.Pos) (c : s.q1234.Pos)
    (d : s.q0124.Neg) (e : s.q0234.Neg) : s.start ⟶ s.start :=
  s.positive a b c d e

example (a : s.q0123.Neg) (b : s.q0134.Neg) (c : s.q1234.Neg)
    (d : s.q0124.Pos) (e : s.q0234.Pos) : s.start ⟶ s.start :=
  s.negative e d c b a

example {A : B} (E : Gray.Algebra G A) :
    (moduleSimplex E.regular).circuit E.assoc E.assoc E.assoc E.assoc E.assoc = Iso.refl _ :=
  module_circuit E.regular

variable {k : Type t} [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (h : TensorLinear k G)

example : s.Pos k →ₗ[k] k := s.zPos h (S.trace k h _ _)
example : s.Neg k →ₗ[k] k := s.zNeg h (S.trace k h _ _)

example (q : Tetra G) : k →ₗ[k] q.Pos ⊗[k] q.Neg :=
  q.copairing S.planar h (bends S)

example (hs : S.Spherical) (o : Bool) (x : ∀ i, (s.face o i).space) :
    s.form h (S.trace k h _ _) o x = scalar k G.unit (S.back (s.coupon o x)) :=
  s.form_back S h hs o x

example : s.double.domain k := s.double.frontState S.planar h (bends S)

example {ι σ : Type*} [Fintype ι] [Fintype σ] (N : Network G ι σ) :
    N.amplitude S h = N.action h (S.trace k h) (N.frontState S.planar h (bends S)) := rfl

end

section Partition
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (k : Type t) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FiniteSemisimple k B] [SimpleObject G.unit] (S : Surface G) (h : TensorLinear k G)

include k in
example : Finite (TenJ.Edge B) := TenJ.Edge.finite (FinitePresemisimple.finiteSimples (k := k))
example : Fintype (Coloring G Double.triangle) := colorFintype k G _
example : k := Double.complex.partition k S h
example : TenJ.empty.partition k S h = 1 := partition_empty k S h

example [Fintype (TenJ.Edge B)] :
    ∑ x : TenJ.Edge B, x.sphere k S h * x.weight k S h = dimension k B :=
  TenJ.Edge.weighted_spheres k S h

open scoped Classical in
example {E ι σ : Type*} {L : E × E × E → Type*} [Fintype E] [∀ a, Fintype (L a)]
    [Fintype ι] [Fintype σ] (K : Geometry L ι σ) (x : E → TenJ.Edge B) (f : Extension G x L) :
    K.term k S h x f = 0 ↔ (K.network G x f).amplitude S h = 0 :=
  K.term_eq_zero_iff k S h x f

end Partition

#print axioms Simplex.exchange
#print axioms Simplex.circuit_eq_refl_iff
#print axioms Simplex.zPos_apply
#print axioms Simplex.zNeg_apply
#print axioms Simplex.zPos_rotate
#print axioms Simplex.form_pos
#print axioms Simplex.form_neg
#print axioms module_long
#print axioms module_short
#print axioms module_circuit
#print axioms module_zPos
#print axioms module_zNeg
#print axioms CyclicTrace.perfect
#print axioms CyclicTrace.copairing_congr
#print axioms resolve_cup
#print axioms resolve_flip_cup
#print axioms cup_eq_sum
#print axioms productCup_eq_sum
#print axioms Network.action_apply
#print axioms Network.value_eq_sum
#print axioms Tetra.perfect
#print axioms Tetra.copairing
#print axioms Network.frontValue_eq_sum
#print axioms Simplex.form_back
#print axioms Network.amplitude_eq_sum
#print axioms Simplex.double_apply
#print axioms TenJ.Edge.of_eq_iff
#print axioms TenJ.Edge.count_pos
#print axioms TenJ.Edge.weight_ne_zero
#print axioms TenJ.Edge.sphere_mul_weight_real
#print axioms TenJ.Edge.weights_cyclotomic
#print axioms TenJ.Edge.weighted_spheres
#print axioms colorFintype
#print axioms Geometry.network
#print axioms Geometry.weight_ne_zero
#print axioms Geometry.term_eq_zero_iff
#print axioms Geometry.partition
#print axioms Geometry.partition_factor
#print axioms Geometry.partition_expansion
#print axioms TenJ.Edge.component_bijective
#print axioms TenJ.Edge.count_one
#print axioms TenJ.Edge.weight_rank_one
#print axioms Geometry.partition_unit_dimensions
#print axioms partition_empty
#print axioms Double.partition_eq
