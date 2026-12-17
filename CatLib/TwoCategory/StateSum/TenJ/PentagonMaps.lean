/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:20:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Short
public import CatLib.TwoCategory.StateSum.TenJ.Colors

/-! # Composition around the pentagon

Douglas–Reutter, §4.3. Each longside channel has an internal edge
`13` and internal triangles `013, 123, 134`. The direct sum maps to
the common boundary by the three original arcs. The shortside
equivalence then gives a unique expansion of this map in two faces.
We evaluate the original 10j symbols against these boundary maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Simplex
open CategoryTheory Bicategory Gray
open scoped Classical TensorProduct _root_.DirectSum
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G) [∀ X Y : B, Abelian (X ⟶ Y)]

/-- The four independent labels in the longside sum. -/
structure LongLabel where
  x : Edge B
  i013 : SimpleClass (G.obj s.e01 x.obj ⟶ s.e03)
  i123 : SimpleClass (G.obj s.e12 s.e23 ⟶ x.obj)
  i134 : SimpleClass (G.obj x.obj s.e34 ⟶ s.e14)

/-- Replace the four internal labels and preserve the outer boundary. -/
abbrev with13 (i : s.LongLabel) : Simplex G :=
  { s with e13 := i.x.obj, t013 := i.i013.rep, t123 := i.i123.rep, t134 := i.i134.rep }

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The three positive tetrahedron spaces on a single long path. -/
abbrev Triple := s.q0123.Pos ⊗[k] (s.q0134.Pos ⊗[k] s.q1234.Pos)

/-- Input of the positive longside composite. -/
abbrev LongDomain := ⨁ i : s.LongLabel, (s.with13 i).Triple k

variable {k} [LocallyFiniteSemisimple k B] (h : TensorLinear k G)

/-- Compose three faces `0123, 0134, 1234` using the tensor action. -/
def composeThree : s.Triple k →ₗ[k] (s.start ⟶ s.fourth) := by
  let _ := h.left_add
  let _ := h.left_linear
  let _ := h.right_add
  let _ := h.right_linear
  let _ : s.a0123.F.Additive := by dsimp only [a0123]; infer_instance
  let _ : s.a0134.F.Additive := by dsimp only [a0134]; infer_instance
  let _ : s.a1234.F.Additive := by dsimp only [a1234]; infer_instance
  exact join (s.a0123.linear k (by dsimp only [a0123]; infer_instance))
    (join (s.a0134.linear k (by dsimp only [a0134]; infer_instance))
      (s.a1234.linear k (by dsimp only [a1234]; infer_instance)))

/-- The map `LC₊` adds the three-face composites of the summands. -/
def longSide : s.LongDomain k →ₗ[k] (s.start ⟶ s.fourth) :=
  DirectSum.toModule k _ _ fun i => (s.with13 i).composeThree h

theorem longSide_single (i : s.LongLabel) (a : (s.with13 i).q0123.Pos)
    (b : (s.with13 i).q0134.Pos) (c : (s.with13 i).q1234.Pos) :
    s.longSide h (DirectSum.lof k _ _ i (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
      (s.with13 i).a0123.map a ≫ (s.with13 i).a0134.map b ≫ (s.with13 i).a1234.map c := by
  rw [longSide, DirectSum.toModule_lof]
  rfl

variable [IsAlgClosed k] [Fintype s.ShortLabel] (P : Planar B)

/-- Any two choices of bends give the same forward map, since pure
face vectors span every summand. -/
theorem shortSide_eq (Q : Planar B) : s.shortSide k P = s.shortSide k Q := by
  apply LinearEquiv.toLinearMap_injective
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact (s.shortSide_single k P i u v).trans (s.shortSide_single k Q i u v).symm

/-- Compose the three faces and expand the result on the short path,
`SC₊⁻¹ ∘ LC₊`. -/
def reassociate : s.LongDomain k →ₗ[k] s.ShortDomain k :=
  (s.shortSide k P).symm.toLinearMap.comp (s.longSide h)

theorem shortSide_reassociate (w : s.LongDomain k) :
    s.shortSide k P (s.reassociate h P w) = s.longSide h w :=
  (s.shortSide k P).apply_symm_apply _

/-- The resulting expansion is independent of the chosen planar structure. -/
theorem reassociate_eq (Q : Planar B) : s.reassociate h P = s.reassociate h Q := by
  unfold reassociate
  rw [s.shortSide_eq P Q]

/-- This expansion is characterized by its sewn boundary. -/
theorem reassociate_unique (w : s.LongDomain k) (z : s.ShortDomain k) :
    z = s.reassociate h P w ↔ s.shortSide k P z = s.longSide h w :=
  (s.shortSide k P).eq_symm_apply

variable (T : CyclicTrace k (s.input ⟶ s.e04) k)

/-- Closing the expansion against two negative faces computes the
positive 10j symbol for each choice of the five internal labels. -/
theorem reassociate_zPos (i : s.LongLabel) (j : s.ShortLabel)
    (a : (s.with13 i).q0123.Pos) (b : (s.with13 i).q0134.Pos) (c : (s.with13 i).q1234.Pos)
    (d : (s.with024 j.rep).q0124.Neg) (e : (s.with024 j.rep).q0234.Neg) :
    T.tr s.start (s.shortSide k P (s.reassociate h P
      (DirectSum.lof k _ _ i (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) ≫
        (s.with024 j.rep).a0124.rev.map d ≫ (s.with024 j.rep).a0234.rev.map e) =
      ((s.with13 i).with024 j.rep).zPos h T
        (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] (d ⊗ₜ[k] e)))) := by
  rw [shortSide_reassociate, longSide_single, zPos_apply, Category.assoc, Category.assoc]
  rfl

/-- The other orientation evaluates the two positive faces against
the three negative ones. -/
theorem shortSide_zNeg (i : s.LongLabel) (j : s.ShortLabel)
    (e : (s.with024 j.rep).q0234.Pos) (d : (s.with024 j.rep).q0124.Pos)
    (c : (s.with13 i).q1234.Neg) (b : (s.with13 i).q0134.Neg) (a : (s.with13 i).q0123.Neg) :
    T.tr s.start (s.shortSide k P (DirectSum.lof k _ _ j (e ⊗ₜ[k] d)) ≫
      (s.with13 i).a1234.rev.map c ≫ (s.with13 i).a0134.rev.map b ≫
        (s.with13 i).a0123.rev.map a) =
      ((s.with13 i).with024 j.rep).zNeg h T
        (e ⊗ₜ[k] (d ⊗ₜ[k] (c ⊗ₜ[k] (b ⊗ₜ[k] a)))) := by
  rw [shortSide_single, zNeg_apply, Category.assoc]
  rfl

end CatLib.TwoCategory.StateSum.TenJ.Simplex
