module

public import CatLib.CategoryTheory.Linear.WeightedColors
public import CatLib.TQFT.LinkScalar
public import CatLib.TQFT.LinkingSurgery

/-!
# Formal colors and Kirby stabilization

Use one independent slot for each color to be summed. A fixed labeled
diagram gives a multilinear form on formal simple colors. One can also
assemble a diagram from a coloring, for example to split off a new unknot.
Here a linking matrix is supplied separately. Its signature and both
stabilization corrections are computed, with no external link value.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§4.1, and Turaev, *Quantum Invariants of Knots and 3-Manifolds*, II.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.TQFT.LinkDiagram
open FusionCenter

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "L" => SimpleClass C
local notation "colors" => (fun i : L => SimpleClass.rep i)

/-- Evaluate `A` multilinearly in its label slots. Repeated occurrences
of the same slot receive one common simple representative. -/
def weighted (A : LinkDiagram ι) : MultilinearMap k (fun _ : ι => L → k) k :=
  WeightedColors.extend (fun c => scalar k (fun i => (c i : L).rep) r A)

/-- On basis vectors `δ_(c i)` recover the original RT value. -/
theorem weighted_single (A : LinkDiagram ι) (c : ι → L) :
    weighted k r A (fun i => Pi.single (c i) 1) = scalar k (fun i => (c i).rep) r A :=
  WeightedColors.extend_single _ c

/-- The formal Kirby color `Ω = ∑ᵢ dᵢ [Xᵢ]` in coordinates. -/
abbrev kirbyColor : L → k := ribbonSimpleDimensionOver k r

/-- Evaluate a family of colored diagrams, one slot per indexed component,
at `Ω` in each slot. This also permits two components with the same color. -/
def kirby (A : (ι → L) → LinkDiagram L) : k :=
  WeightedColors.extend (fun c => scalar k colors r (A c)) (fun _ => kirbyColor k r)

/-- Evaluate a split union in disjoint color variables `ι ⊕ κ`. -/
def juxtapose {α : Type*} (A : (ι → α) → LinkDiagram α) (B : (κ → α) → LinkDiagram α)
    (c : ι ⊕ κ → α) : LinkDiagram α :=
  split (A (c ∘ Sum.inl)) (B (c ∘ Sum.inr))

/-- The Kirby sums separate over a split union, `RTΩ(A ⊔ B) = RTΩ(A) RTΩ(B)`. -/
theorem kirby_juxtapose (A : (ι → L) → LinkDiagram L) (B : (κ → L) → LinkDiagram L) :
    kirby k r (juxtapose A B) = kirby k r A * kirby k r B := by
  simp only [kirby, juxtapose, scalar_split]
  exact WeightedColors.extend_split (fun c => scalar k colors r (A c))
    (fun c => scalar k colors r (B c)) (fun _ => kirbyColor k r)

/-- A single component contributes the full framing moment `∑ᵢ θᵢ^m dᵢ²`. -/
theorem kirby_unknot (m : ℤ) :
    kirby k r (fun c : Unit → L => unknot (c ()) m) = r.kirbyUnknot k m := by
  rw [kirby, WeightedColors.extend_punit, RibbonStructure.kirbyUnknot]
  exact Finset.sum_congr rfl fun i _ => congrArg (kirbyColor k r i * ·)
    (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (value_unknot colors r i m))

/-- Adjoin an independent split unknot with framing `m`. -/
def stabilize {α : Type*} (A : (ι → α) → LinkDiagram α) (m : ℤ) :=
  juxtapose A (fun c : Unit → α => unknot (c ()) m)

theorem kirby_stabilize (A : (ι → L) → LinkDiagram L) (m : ℤ) :
    kirby k r (stabilize A m) = kirby k r A * r.kirbyUnknot k m := by
  rw [stabilize, kirby_juxtapose, kirby_unknot]

variable [IsAlgClosed k] (hm : r.IsModular k) (D : kˣ) [DecidableEq ι]
    (M : Matrix ι ι ℤ) (A : (ι → SimpleClass C) → LinkDiagram (SimpleClass C))
local notation "b" => RibbonStructure.surgeryCorrection k r hm D

/-- Positive stabilization cancels the scalar `p+` with the change of signature. -/
theorem normalized_positive :
    LinkingMatrix.normalized D b (LinkingMatrix.stabilize M 1) (kirby k r (stabilize A 1)) =
      LinkingMatrix.normalized D b M (kirby k r A) := by
  rw [kirby_stabilize]
  exact LinkingMatrix.normalized_stabilize_positive D M r hm _

/-- Negative stabilization uses `D² = K` to cancel `p−`. -/
theorem normalized_negative (hD : (D : k) ^ 2 = ∑ i : L, ribbonSimpleDimensionOver k r i ^ 2) :
    LinkingMatrix.normalized D b (LinkingMatrix.stabilize M (-1)) (kirby k r (stabilize A (-1))) =
      LinkingMatrix.normalized D b M (kirby k r A) := by
  rw [kirby_stabilize]
  exact LinkingMatrix.normalized_stabilize_negative D M r hm hD _

end CatLib.TQFT.LinkDiagram
