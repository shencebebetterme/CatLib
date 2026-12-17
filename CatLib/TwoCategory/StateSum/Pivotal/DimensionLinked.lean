/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:01:11 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.DimensionPairing
public import CatLib.TwoCategory.Resolution
import CatLib.CategoryTheory.Semisimple.SupportedObjects

/-! # Dimensions on a component

For simple `X,Y` in the same component the sum of the squares of
the dimensions of simple `g : X ⟶ Y` is `dim(X) * dim(Y) * loopDim k X`.
This is the weighted version of Douglas–Reutter, Proposition 1.2.27,
used in Appendix B, Proposition B.3. Comparing two different cuts of a
multiplicity sum avoids any choice of a basis of the space of coupons.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {X A Y : B} (S : Surface G)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

/-- A direct sum of target regions decomposes a strand into its
projection–inclusion composites. -/
theorem dim_sum_target {J : Type*} [Fintype J] {D : J → B} (p : DirectSum D Y)
    (f : A ⟶ Y) :
    S.dim k lin f = ∑ j, S.dim k lin ((f ≫ p.π j) ≫ p.ι₀ j) := by
  unfold dim
  rw [trace_resolution _ (p.componentProjection f) (p.componentInclusion f)
    (p.resolution_total f)]
  simp

/-- A simple middle object gives a common ratio for the incoming sum. -/
theorem dim_sum_ratio (X : B) [SimpleObject A] (f : A ⟶ Y)
    [Fintype (SimpleClass (X ⟶ A))] :
    ∑ i : SimpleClass (X ⟶ A), S.dim k lin i.rep * S.dim k lin (i.rep ≫ f) =
      (∑ i : SimpleClass (X ⟶ A), S.dim k lin i.rep ^ 2) *
        (S.dim k lin f / S.dim k lin (𝟙 A)) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.dim_comp, sq, mul_div_assoc, mul_assoc]

namespace Circular
variable {S} (c : S.Circular)
include c

/-- The linked-simple sum of squares with the intrinsic dimension at `X`.
Only one nonzero arrow is needed to cancel a common factor. -/
theorem dim_sq_linked [HasAdjoints B] [SimpleObject X] [SimpleObject Y]
    (h : Linked X Y) [Fintype (SimpleClass (X ⟶ Y))] :
    ∑ i : SimpleClass (X ⟶ Y), S.dim k lin i.rep ^ 2 =
      loopDim k X * S.dim k lin (𝟙 X) * S.dim k lin (𝟙 Y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨j⟩ := (LocallyFiniteSemisimple.semisimple (k := k) u).nonempty_simpleClass hu
  let := LocallyFiniteSemisimple.finite (k := k) X X
  let := SimpleClass.fintype k (X ⟶ X)
  have t := S.dim_transpose k lin X (S.planar.dual j.rep).out
  rw [S.dim_sum_ratio, S.dim_sum_ratio, c.dim_star k lin, c.dim_sq_loops k lin] at t
  have a : S.dim k lin (𝟙 X) ≠ 0 := S.F_ne_zero k lin X
  have b : S.dim k lin (𝟙 Y) ≠ 0 := S.F_ne_zero k lin Y
  have d : S.dim k lin j.rep ≠ 0 := S.planar.dimension_ne_zero k lin (S.positive X) j.rep
  apply mul_right_cancel₀ (div_ne_zero d b)
  rw [← t]
  field_simp

/-- For a fixed incoming colour `X` and a strand ending in a simple
region `Y`, the incoming sum is supported on the component of `Y`.
The domain of the strand is unrestricted. -/
theorem dim_sum_linked [HasAdjoints B] [SimpleObject X] [SimpleObject Y]
    (h : Linked X Y) (f : A ⟶ Y) [Fintype (SimpleClass (X ⟶ A))] :
    ∑ i : SimpleClass (X ⟶ A), S.dim k lin i.rep * S.dim k lin (i.rep ≫ f) =
      loopDim k X * S.dim k lin (𝟙 X) * S.dim k lin f := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := SimpleClass.fintype k (X ⟶ Y)
  have b : S.dim k lin (𝟙 Y) ≠ 0 := S.F_ne_zero k lin Y
  rw [S.dim_transpose k lin X (S.planar.dual f).out,
    S.dim_sum_ratio, c.dim_sq_linked k lin h, c.dim_star k lin, mul_assoc _ (S.dim k lin (𝟙 Y)),
    mul_div_cancel₀ _ b]

omit c in
theorem dim_sum_unlinked (h : ¬ Linked X Y) (f : A ⟶ Y)
    [Fintype (SimpleClass (X ⟶ A))] :
    ∑ i : SimpleClass (X ⟶ A), S.dim k lin i.rep * S.dim k lin (i.rep ≫ f) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have z : Limits.IsZero (i.rep ≫ f) := by
    by_contra hn
    exact h ⟨_,hn⟩
  simp [dim, (Limits.IsZero.iff_id_eq_zero _).mp z]

end Circular
end CatLib.TwoCategory.StateSum.Surface
