/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:27 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Duality
public import CatLib.TwoCategory.StateSum.TenJ.Pentagon

/-! # The two 10j symbols as tensor-linear maps

Definition 3.3.8 of Douglas–Reutter. Each face contributes its genuine
space of parallel 2-cells. The positive and negative kernels differ by
orientation and order. A cyclic trace evaluates these endomorphisms
without dependence on the cut in the boundary circuit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t

/-- Compose two tensor-linear families of arrows.
On pure inputs this is `(u,v) ↦ a u ≫ b v`. -/
def join {k U V C : Type*} [Field k] [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
    [Category* C] [Preadditive C] [Linear k C] {x y z : C}
    (a : U →ₗ[k] (x ⟶ y)) (b : V →ₗ[k] (y ⟶ z)) :
    (U ⊗[k] V) →ₗ[k] (x ⟶ z) :=
  (TensorProduct.lift (Linear.comp x y z)).comp (TensorProduct.map a b)

namespace Simplex
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G) {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B] (h : TensorLinear k G)

variable (k) in
/-- Boundary space with the orientation of the ordered vertices. -/
abbrev Pos :=
  s.q0123.Pos ⊗[k] (s.q0134.Pos ⊗[k] (s.q1234.Pos ⊗[k] (s.q0124.Neg ⊗[k] s.q0234.Neg)))

variable (k) in
/-- Boundary space with orientation opposite to that of the ordered vertices. -/
abbrev Neg :=
  s.q0234.Pos ⊗[k] (s.q0124.Pos ⊗[k] (s.q1234.Neg ⊗[k] (s.q0134.Neg ⊗[k] s.q0123.Neg)))

/-- The positive pentagonator on the tensor product of face spaces. -/
def positiveLinear : s.Pos k →ₗ[k] (s.start ⟶ s.start) := by
  let _ := h.left_add
  let _ := h.left_linear
  let _ := h.right_add
  let _ := h.right_linear
  let _ : s.a0123.F.Additive := by dsimp only [a0123]; infer_instance
  let _ : s.a0134.F.Additive := by dsimp only [a0134]; infer_instance
  let _ : s.a1234.F.Additive := by dsimp only [a1234]; infer_instance
  let _ : s.a0124.F.Additive := by dsimp only [a0124]; infer_instance
  let _ : s.a0234.F.Additive := by dsimp only [a0234]; infer_instance
  exact join (s.a0123.linear k (by dsimp only [a0123]; infer_instance))
    (join (s.a0134.linear k (by dsimp only [a0134]; infer_instance))
    (join (s.a1234.linear k (by dsimp only [a1234]; infer_instance))
    (join (s.a0124.linearRev k (by dsimp only [a0124]; infer_instance)) (s.a0234.linearRev k (by dsimp only [a0234]; infer_instance)))))

/-- The negative pentagonator on the tensor product of face spaces. -/
def negativeLinear : s.Neg k →ₗ[k] (s.start ⟶ s.start) := by
  let _ := h.left_add
  let _ := h.left_linear
  let _ := h.right_add
  let _ := h.right_linear
  let _ : s.a0123.F.Additive := by dsimp only [a0123]; infer_instance
  let _ : s.a0134.F.Additive := by dsimp only [a0134]; infer_instance
  let _ : s.a1234.F.Additive := by dsimp only [a1234]; infer_instance
  let _ : s.a0124.F.Additive := by dsimp only [a0124]; infer_instance
  let _ : s.a0234.F.Additive := by dsimp only [a0234]; infer_instance
  exact join (s.a0234.linear k (by dsimp only [a0234]; infer_instance))
    (join (s.a0124.linear k (by dsimp only [a0124]; infer_instance))
    (join (s.a1234.linearRev k (by dsimp only [a1234]; infer_instance))
    (join (s.a0134.linearRev k (by dsimp only [a0134]; infer_instance)) (s.a0123.linearRev k (by dsimp only [a0123]; infer_instance)))))

variable (T : CyclicTrace k (s.input ⟶ s.e04) k)

/-- The 10j symbol for a positive 4-simplex. -/
def zPos : s.Pos k →ₗ[k] k := (T.tr s.start).comp (s.positiveLinear h)

/-- The 10j symbol for a negative 4-simplex. -/
def zNeg : s.Neg k →ₗ[k] k := (T.tr s.start).comp (s.negativeLinear h)

theorem zPos_apply (a : s.q0123.Pos) (b : s.q0134.Pos) (c : s.q1234.Pos)
    (d : s.q0124.Neg) (e : s.q0234.Neg) :
    s.zPos h T (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] (d ⊗ₜ[k] e)))) =
      T.tr s.start (s.positive a b c d e) := rfl

theorem zNeg_apply (e : s.q0234.Pos) (d : s.q0124.Pos) (c : s.q1234.Neg)
    (b : s.q0134.Neg) (a : s.q0123.Neg) :
    s.zNeg h T (e ⊗ₜ[k] (d ⊗ₜ[k] (c ⊗ₜ[k] (b ⊗ₜ[k] a)))) =
      T.tr s.start (s.negative e d c b a) := rfl

/-- Cutting the long positive side after face `0123` computes the same scalar. -/
theorem zPos_rotate (a : s.q0123.Pos) (b : s.q0134.Pos) (c : s.q1234.Pos)
    (d : s.q0124.Neg) (e : s.q0234.Neg) :
    s.zPos h T (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] (d ⊗ₜ[k] e)))) =
      T.tr s.second (s.a0134.map b ≫ s.a1234.map c ≫ s.a0124.rev.map d ≫
        s.a0234.rev.map e ≫ s.a0123.map a) := by
  rw [zPos_apply, positive, T.cyclic]
  simp only [Category.assoc]

end Simplex
end CatLib.TwoCategory.StateSum.TenJ
