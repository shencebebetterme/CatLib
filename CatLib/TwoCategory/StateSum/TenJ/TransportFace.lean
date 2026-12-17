/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:00:54 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Transport

/-! # Transport of signed 10j forms

On any change of the ten triangle representatives compatible with the
five endpoint identifications, the trace of the conjugated coupon is
unchanged. The same transport acts on both occurrences of a tetrahedron.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

namespace Face
variable (f : Face G)

/-- The signed face after changing the triangle representatives. -/
def change (d : f.tetra.Change) : Face G := ⟨d.target,f.pos⟩

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

variable (k) in
/-- Transport of an oriented associator space. -/
def lift (d : f.tetra.Change) : f.space ≃ₗ[k] (f.change d).space := by
  rcases f with ⟨q,_|_⟩
  · exact d.neg k
  · exact d.pos k

omit [∀ X Y : B, Abelian (X ⟶ Y)] in
theorem congr_change {f g : Face G} (h : f = g) {d : f.tetra.Change}
    {e : g.tetra.Change} (s : HEq d e) : f.change d = g.change e := by
  subst g
  cases s
  rfl

theorem natural {f g : Face G} (h : f = g) {d : f.tetra.Change}
    {e : g.tetra.Change} (s : HEq d e) (u : f.space) :
    transport k (congr_change h s) (f.lift k d u) =
      g.lift k e (transport k h u) := by
  subst g
  cases s
  rfl

end Face

namespace Simplex.Change
variable {s : Simplex G} (d : Change s)

/-- Restrict the ten comparisons to the chosen signed face. -/
def slot (o : Bool) (i : Slot) : (s.face o i).tetra.Change := by
  cases o <;> cases i
  · exact d.q0234
  · exact d.q0124
  · exact d.q1234
  · exact d.q0134
  · exact d.q0123
  · exact d.q0123
  · exact d.q0134
  · exact d.q1234
  · exact d.q0124
  · exact d.q0234

theorem restrict (o : Bool) (i : Slot) :
    (s.face o i).change (d.slot o i) = d.target.face o i := by
  cases o <;> cases i <;> rfl

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

variable (k) in
/-- Place the five transformed vectors in the new simplex. -/
def send (o : Bool) (i : Slot) : (s.face o i).space ≃ₗ[k] (d.target.face o i).space :=
  ((s.face o i).lift k (d.slot o i)).trans (Face.transport k (d.restrict o i))

private theorem cyclic {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (T : CyclicTrace k C k) {p q : C} (f : p ≅ q) {a : p ⟶ p} {b : q ⟶ q}
    (w : f.hom ≫ b = a ≫ f.hom) : T.tr q b = T.tr p a := by
  calc
    _ = T.tr q (f.inv ≫ (f.hom ≫ b)) := by simp
    _ = T.tr p a := by rw [w,T.cyclic]; simp

variable [LocallyLinear k B] (h : TensorLinear k G) (T : CyclicTrace k (s.input ⟶ s.e04) k)

/-- The oriented 10j forms intertwine the five transports for every
choice of boundary state vectors and every cyclic trace. -/
theorem form (e : Lift d) (o : Bool) (x : ∀ i, (s.face o i).space) :
    d.target.form h T o (fun i => d.send k o i (x i)) = s.form h T o x := by
  cases o
  · rw [form_neg,form_neg]
    exact cyclic T e.start (e.negative k (x .one) (x .two) (x .three) (x .four) (x .five))
  · rw [form_pos,form_pos]
    exact cyclic T e.start (e.positive k (x .one) (x .two) (x .three) (x .four) (x .five))

end Simplex.Change
end CatLib.TwoCategory.StateSum.TenJ
