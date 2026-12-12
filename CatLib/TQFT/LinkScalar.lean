module

public import CatLib.TQFT.LinkInvariant
public import CatLib.TQFT.ParallelTrace

/-!
# Scalar evaluations of link diagrams

Apply the coefficient identification `End(𝟙) ≃ₐ[k] k` after taking the
RT value. The positive Hopf diagram uses two positive crossings. The
Bakalov–Kirillov convention dualizes its first color, as in §3.1 of
*Lectures on Tensor Categories and Modular Functors*.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.TQFT.LinkDiagram
open FusionCenter

variable (k : Type*) [Field k] {ι : Type*} {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (F : ι → C) (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "colors" => (fun i : L => SimpleClass.rep i)

/-- The scalar attached to a colored diagram, using `k ≃ₐ[k] End(𝟙)`. -/
def scalar (A : LinkDiagram ι) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (value F r A)

@[simp] theorem scalar_empty : scalar k F r empty = 1 := by
  rw [scalar, value_empty, map_one]

theorem scalar_split (A B : LinkDiagram ι) :
    scalar k F r (split A B) = scalar k F r A * scalar k F r B := by
  rw [scalar, value_split, map_mul]
  rfl

/-- On the two positive colors `i,j`, the diagram `σ₁²` has scalar `S i j`. -/
theorem scalar_hopf (i j : L) :
    scalar k colors r (hopf (.of (.up i)) (.of (.up j))) = r.sMatrix k i j := by
  rw [scalar, value_hopf]
  exact r.positiveHopf_rep k i j

/-- A zero-framed loop is the categorical dimension `dᵢ`. -/
theorem scalar_loop (i : L) :
    scalar k colors r (unknot i 0) = ribbonSimpleDimensionOver k r i := by
  rw [scalar, value_unknot, r.framedUnknot_zero]
  rfl

variable [IsAlgClosed k]

/-- Evaluate any integral framing, including `m < 0`, as `θᵢ^m dᵢ`. -/
theorem scalar_unknot (i : L) (m : ℤ) :
    scalar k colors r (unknot i m) = twistScalar k r i ^ m * ribbonSimpleDimensionOver k r i := by
  rw [scalar, value_unknot]
  exact r.framedUnknot_rep k i m

/-- Reversing the first strand gives `hopfLinkMatrix i j`. -/
theorem scalar_hopf_reversed (i j : L) :
    scalar k colors r (hopf (.of (.down i)) (.of (.up j))) = hopfLinkMatrix k r i j := by
  rw [scalar, value_hopf]
  exact r.positiveHopf_dual_left k i j

variable [Fintype (SimpleClass C)]

/-- Fuse parallel colors `X,Y` before closing the framed meridian. The
coefficient `Nᵢ` counts all copies of the simple `i` in the cable. -/
theorem scalar_framedMeridian (X Y : Word L) (j : L) (m : ℤ) :
    scalar k colors r (closure (((RibbonDiagram.twist (X ⊗ Y) m).right (.of (.up j))).seq
      ((RibbonDiagram.over (X ⊗ Y) (.of (.up j))).seq
        (RibbonDiagram.over (.of (.up j)) (X ⊗ Y))))) =
    ∑ i : L, (fusionMultiplicity k (Word.eval colors X) (Word.eval colors Y) i.rep : k) *
      (twistScalar k r i ^ m * r.sMatrix k i j) := by
  rw [scalar, value_closure]
  unfold RibbonDiagram.eval
  rw [Planar.eval_seq, Planar.eval_right]
  exact r.framedMeridian_parallel k (Word.eval colors X) (Word.eval colors Y) j m

end CatLib.TQFT.LinkDiagram
