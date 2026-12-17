/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:01:15 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Symbol
public import Mathlib.Tactic.DeriveFintype

/-! # The 10j symbol indexed by oriented boundary occurrences

The five slots are in the order of traversal of the pentagon.
Face orientations are induced from the local 4-simplex sign. Thus
each of the two local maps can be fed to a single global contraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t

/-- Positions along the boundary, in traversal order. -/
inductive Slot where
  | one | two | three | four | five
  deriving DecidableEq, Fintype

/-- Put a five-tuple in the traversal order. -/
abbrev slots {A : Type*} (a b c d e : A) : Slot → A
  | .one => a
  | .two => b
  | .three => c
  | .four => d
  | .five => e

section
variable {k : Type*} [Field k] (U : Slot → Type*) [∀ i, AddCommGroup (U i)]
    [∀ i, Module k (U i)]

/-- Assemble a dependent family of five vectors into the right-associated
tensor product in traversal order. -/
def pack : MultilinearMap k U
    (U .one ⊗[k] (U .two ⊗[k] (U .three ⊗[k] (U .four ⊗[k] U .five)))) :=
  MultilinearMap.mk' (fun x => x .one ⊗ₜ[k] (x .two ⊗ₜ[k] (x .three ⊗ₜ[k] (x .four ⊗ₜ[k] x .five))))
    (by
      intro m i x y
      cases i <;> simp [Function.update, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (by
      intro m i r x
      cases i <;> simp [Function.update, ← TensorProduct.smul_tmul'])

end

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

/-- An oriented occurrence of a labelled tetrahedron.
The value `true` denotes positive orientation. -/
structure Face (G : MonoidStructure B) where
  tetra : Tetra G
  pos : Bool

/-- The selected vector space is `V⁺` or `V⁻` according to the sign. -/
abbrev Face.space (q : Face G) :=
  (if q.pos then q.tetra.left else q.tetra.right) ⟶
    (if q.pos then q.tetra.right else q.tetra.left)

namespace Simplex
variable (s : Simplex G)

/-- Induced boundary orientations of faces in the order of Definition 3.3.8. -/
abbrev face : Bool → Slot → Face G
  | true => slots ⟨s.q0123,true⟩ ⟨s.q0134,true⟩ ⟨s.q1234,true⟩ ⟨s.q0124,false⟩ ⟨s.q0234,false⟩
  | false => slots ⟨s.q0234,true⟩ ⟨s.q0124,true⟩ ⟨s.q1234,false⟩ ⟨s.q0134,false⟩ ⟨s.q0123,false⟩

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B] (h : TensorLinear k G)
    (T : CyclicTrace k (s.input ⟶ s.e04) k)

variable (k) in
/-- A pure tensor with explicit input and output positions. -/
def boundary (a b c d e : Face G) : MultilinearMap k (fun i : Slot =>
    (slots a b c d e i).space) (a.space ⊗[k] (b.space ⊗[k]
      (c.space ⊗[k] (d.space ⊗[k] e.space)))) :=
  pack (k := k) (fun i : Slot => (slots a b c d e i).space)

/-- The multilinear form on the five face occurrences of a signed simplex. -/
def form (o : Bool) : MultilinearMap k (fun i => (s.face o i).space) k := by
  cases o
  · exact (s.zNeg h T).compMultilinearMap
      (boundary k ⟨s.q0234,true⟩ ⟨s.q0124,true⟩ ⟨s.q1234,false⟩ ⟨s.q0134,false⟩ ⟨s.q0123,false⟩)
  · exact (s.zPos h T).compMultilinearMap
      (boundary k ⟨s.q0123,true⟩ ⟨s.q0134,true⟩ ⟨s.q1234,true⟩ ⟨s.q0124,false⟩ ⟨s.q0234,false⟩)

theorem form_pos (x : ∀ i, (s.face true i).space) :
    s.form h T true x = T.tr s.start (s.positive (x .one) (x .two) (x .three) (x .four) (x .five)) := rfl

theorem form_neg (x : ∀ i, (s.face false i).space) :
    s.form h T false x = T.tr s.start (s.negative (x .one) (x .two) (x .three) (x .four) (x .five)) := rfl

end Simplex
end CatLib.TwoCategory.StateSum.TenJ
