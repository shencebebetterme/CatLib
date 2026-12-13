module

public import CatLib.FusionCategory.Frobenius.CenterExpansion
public import CatLib.FusionCategory.Frobenius.TraceIdentity
public import CatLib.FusionCategory.Frobenius.GeneratorCovers
public import CatLib.FusionCategory.Frobenius.DiagonalMoves
public import CatLib.FusionCategory.Frobenius.CoordinateTrace
public import CatLib.FusionCategory.Frobenius.WordProjection
public import CatLib.FusionCategory.Frobenius.ScalarGain
import all CatLib.FusionCategory.Frobenius.LocalTrace

/-! # Bounding the partial trace of the explicit diagonal action

The inputs here come from §§5–7 of Hexagon 2612.01644v1. The word
retraction, the dimension and scalar action of the diagonal object,
and the expansion of every iterate are theorems.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Module
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {Word : E → Prop} {s : WordMoves Word} {w : AbsoluteValue ℂ ℝ≥0}
    {r : PivotalStructure E} (t : WordCoordinates s r w)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
local notation "J" => T.tensor.obj
local notation "B₀" => obj ℂ T
local notation "H" => pair ℂ T

/-- Only the indicated fragment of the source norm on the center
is needed for the expansion. The trace test is the upper bound
on the defect of duality in Lemma 5.1. -/
structure ColumnNorm (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
    (w : AbsoluteValue ℂ ℝ≥0) where
  p : PivotalStructure C
  size : ∀ ⦃A B : C⦄, (A ⟶ B) → ℝ≥0
  scalar : ∀ {A B : C} (c : ℂ) (f : A ⟶ B), size (c • f) = w c * size f
  M : ℝ≥0
  one_le : 1 ≤ M
  traceTest : ∀ {A B : C} (f : A ⟶ B), f ≠ 0 →
    ∃ g : B ⟶ A, 0 < size g ∧ size f * size g ≤ M * w (comparisonTrace ℂ p.iso A (f ≫ g))
  orth : ∀ (A : C) (i : SimpleClass C), ∃ n,
    ∃ b : Basis (Fin n) ℂ (i.rep ⟶ A), ∀ f, size f = Finset.univ.sup fun j => w (b.repr f j)

theorem ColumnNorm.frames {A : Type 1} [Category.{0} A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] (c : ColumnNorm A w) (h : IsNonarchimedean w) :
    ∃ frame : ∀ U : A, BlockFrame SimpleClass.rep U,
      (∀ U j, c.size ((frame U).ι j) ≤ 1) ∧ ∀ U j, c.size ((frame U).π j) ≤ c.M :=
  BlockFrame.exists_bounded c.p w c.size c.M c.traceTest h c.orth

variable {Allowed : Center C → Prop} (p : PivotalStructure C)
    (c : ColumnNorm (Center C) w) (h : SourceMoves p c.size)
    (d : PairMoves ℂ T s c.size Allowed)
    (simple : ∀ j : SimpleClass (Center C), Allowed j.rep)

include hw h d simple in
theorem cleared_of_columnNorm (ha : IsNonarchimedean w) : ∃ z : ℂ, z ≠ 0 ∧ ClearedRows ℂ T s Allowed z := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨frame, col, row⟩ := c.frames ha
  have hm : 0 < c.M := zero_lt_one.trans_le c.one_le
  obtain ⟨z, hz, hz'⟩ := exists_pow_between_of_finitePlace v w hw 1 (by decide)
    (one_div_pos.mpr hm)
  rw [pow_one] at hz hz'
  exact ⟨z, (w.pos_iff.mp hz), rows_of_frame ℂ T s z c.size w c.M
    ((le_div_iff₀ hm).mp hz') c.scalar simple (d.lift h) frame col row⟩

variable [Fintype (SimpleClass C)] (gen : Allowed (centralGenerator C))

include hw h d simple gen in
theorem trace_le_of_rows (hs : t.norm.DirectSumBounds) (hl : t.norm.HasScalarLifts B₀)
    (rows : ∃ z : ℂ, z ≠ 0 ∧ ClearedRows ℂ T s Allowed z) {U : Center C} (hU : Allowed U) :
    t.norm.size (actionPartialTrace r (action ℂ T U.1)) ≤ 1 := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨z, hz, hc⟩ := rows
  obtain ⟨W, hW, q, i, hi⟩ := generator_word_retract T (d.words gen gen) hs.word B₀
  have hu : Word (H U.1) := d.words (d.dual hU) hU
  have shifts := t.norm.hasControlledShifts hs w
    (fun m hm _ _ ↦ exists_pow_between_of_finitePlace v w hw m hm)
    t.norm_scalar hu hW (action ℂ T U.1) q i hi
  let Z (j : SimpleClass (Center C)) := H j.rep.1 ⊗ W
  have hZ (j) : Word (Z j) := s.tensor (d.words (d.dual (simple j)) (simple j)) hW
  refine t.norm.trace_le_one_of_expansion hu hW hl shifts Z hZ
    (fun j ↦ H j.rep.1 ◁ q ≫ action ℂ T j.rep.1 ≫ i) (1 / w z) ?_
  intro m hm
  obtain ⟨n, j, g, hg, eq⟩ := expansion ℂ T s (fun ha ↦ d.words (d.dual ha) ha)
    d.tensor (d.good_join h) hc hU hW q i m hm
  refine ⟨n, j, g, fun a ↦ ?_, eq⟩
  have h := t.norm_good (hg a)
  rw [t.norm_scalar (WordCoordinates.actionWord_mem s hu hW m) (hZ (j a))] at h
  exact (le_div_iff₀' (w.pos hz)).mpr h

include hw h d simple gen in
/-- Lemma 8.2 from the source column estimates, the descended word
coordinates and scalar lifting. The bound holds on every allowed central word. -/
theorem trace_le (hs : t.norm.DirectSumBounds) (hl : t.norm.HasScalarLifts B₀)
    {U : Center C} (hU : Allowed U) :
    t.norm.size (actionPartialTrace r (action ℂ T U.1)) ≤ 1 :=
  trace_le_of_rows T t v hw p c h d simple gen hs hl
    (cleared_of_columnNorm T v hw p c h d simple t.norm_nonarchimedean) hU

include hw h d simple gen in
theorem contractive (hp : p.IsSpherical)
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension ℂ r ((J).obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension ℂ p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension ℂ r ((J).obj (𝟙_ C, mop Y)) = pivotalDimension ℂ p Y)
    (hs : t.norm.DirectSumBounds) (hl : t.norm.HasScalarLifts B₀)
    {V : Center C} (hV : Allowed V) :
    HasContractiveDiagonal p V.1 (sumSquares p) w := by
  refine ⟨E, inferInstance, inferInstance, T, r, Word, t.norm, t.norm_scalar, d.words hV hV, ?_⟩
  have htr := trace_le T t v hw p c h d simple gen hs hl (d.tensor (d.dual hV) hV)
  rw [show ((Vᘁ : Center C) ⊗ V).1 = (V.1ᘁ : C) ⊗ V.1 from rfl] at htr
  have hx := (d.close_le h t hV (actionPartialTrace r (action ℂ T ((V.1ᘁ : C) ⊗ V.1)))).trans htr
  rw [close_partialTrace ℂ T p r hp hL hR V.1] at hx
  exact hx

end CatLib.Frobenius.DiagonalObject
