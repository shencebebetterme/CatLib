/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:59:41 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Gram
public import CatLib.TwoCategory.StateSum.Pivotal.Circular
public import CatLib.TwoCategory.Structural.Dimension.Loop
import CatLib.FusionCategory.Finiteness.ModuleTables
import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # The transpose formula and the norm of loops

Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, Appendix B, Proposition B.3. Moving an arrow across a
sum over simple strands uses just adjunction and additivity. In the
loop case the two opposing closures compute the intrinsic squared norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {X A Y : B} (S : Surface G)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

/-- Isomorphic strands have the same closed dimension. -/
theorem dim_iso {f g : X ⟶ A} (e : f ≅ g) : S.dim k lin f = S.dim k lin g :=
  S.planar.dimension_iso k lin (S.positive X) e

/-- Transposition along `f ⊣ w` exchanges sums over the two incoming
hom categories. This formula does not require a spherical trace. -/
theorem dim_transpose (X : B) {f : A ⟶ Y} {w : Y ⟶ A} (a : Bicategory.Adjunction f w)
    [Fintype (SimpleClass (X ⟶ A))] [Fintype (SimpleClass (X ⟶ Y))] :
    ∑ g : SimpleClass (X ⟶ A), S.dim k lin g.rep * S.dim k lin (g.rep ≫ f) =
    ∑ h : SimpleClass (X ⟶ Y), S.dim k lin h.rep * S.dim k lin (h.rep ≫ w) := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  simp_rw [← S.dim_additive k lin (_ ≫ f), ← S.dim_additive k lin (_ ≫ w),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
  have t := (LocallyFiniteSemisimple.semisimple (k := k) (g.rep ≫ f)).finrank_simple_swap k h
  rw [t, (postcompHomLinearEquiv k a g.rep h.rep).finrank_eq]
  ac_rfl

namespace Circular
variable {S} (c : S.Circular)
include c

/-- A circular trace has `dim(f*) = dim(f)` even for nonsimple endpoints. -/
theorem dim_star (f : A ⟶ Y) :
    S.dim k lin (S.planar.dual f).star = S.dim k lin f := by
  rw [dim, S.evaluate_left k lin (𝟙 (S.planar.dual f).star),
    (S.compatible.flip f).left]
  change S.F k lin Y _ = scalar k G.unit (S.front (𝟙 f))
  rw [c.front_right (𝟙 f)]
  change S.F k lin Y _ = S.F k lin Y ((S.planar.dual f).right (𝟙 f))
  simp [Ambi.left, Ambi.flip, Ambi.right]

omit c [SimpleObject G.unit] in
/-- For any loop on a simple object the scalar of its left closure
is the canonical scalar of the corresponding cup–cap composite. -/
theorem pairingTrace_left [HasAdjoints B] [SimpleObject X] (f : X ⟶ X) :
    letI := endFusion k X
    pairingTrace k (endPairing (S.planar.dual f).out) (endPairing (S.planar.dual f).back) =
      scalar k X ((S.planar.dual f).left (𝟙 f)) := by
  let := endFusion k X
  apply (pairingTrace_eq_iff k _ _ _).mpr
  change (S.planar.dual f).out.unit ≫ (S.planar.dual f).back.counit =
    scalar k X ((S.planar.dual f).left (𝟙 f)) • 𝟙 _
  apply (scalar k X).injective
  simp [Ambi.left]

/-- The value of a loop squared is its pairing norm
times the square of the sphere value at its region. -/
theorem dim_sq_loop [HasAdjoints B] [SimpleObject X] (f : X ⟶ X) :
    letI := endFusion k X
    S.dim k lin f ^ 2 =
      pairingNorm k (endPairing (S.planar.dual f).out) (endPairing (S.planar.dual f).back) *
        S.dim k lin (𝟙 X) ^ 2 := by
  let := endFusion k X
  have r : pairingTrace k (endPairing (S.planar.dual f).back)
      (endPairing (S.planar.dual f).out) = scalar k X ((S.planar.dual f).left (𝟙 f)) := by
    rw [c.loop_trace k lin]
    apply (pairingTrace_eq_iff k _ _ _).mpr
    change (S.planar.dual f).back.unit ≫ (S.planar.dual f).out.counit =
      scalar k X ((S.planar.dual f).right (𝟙 f)) • 𝟙 _
    apply (scalar k X).injective
    simp [Ambi.right]
  have e : S.dim k lin f =
      scalar k X ((S.planar.dual f).left (𝟙 f)) * S.dim k lin (𝟙 X) :=
    S.evaluate_simple k lin (𝟙 f)
  rw [e, mul_pow, pairingNorm, r, pairingTrace_left (S := S) k, sq]

/-- Summing the squared dimensions of all simple loops recovers the
intrinsic dimension of the loop category, with the sphere normalization. -/
theorem dim_sq_loops [HasAdjoints B] (X : B) [SimpleObject X]
    [Fintype (SimpleClass (X ⟶ X))] :
    ∑ i : SimpleClass (X ⟶ X), S.dim k lin i.rep ^ 2 =
      loopDim k X * S.dim k lin (𝟙 X) ^ 2 := by
  let := endRigid X
  let := endFusion k X
  let s := simpleDoubleDualIso (C := X ⟶ X) k
  have eq : loopDim k X = ∑ i : SimpleClass (X ⟶ X), squaredNormOfIso k (s i) := by
    unfold loopDim
    rw [FusionCategory.intrinsicDim_eq k _ s]
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.dim_sq_loop k lin, pairingNorm_eq k _ _ (s i)]

end Circular
end CatLib.TwoCategory.StateSum.Surface
