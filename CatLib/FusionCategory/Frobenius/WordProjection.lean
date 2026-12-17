/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:26:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedBlocks
public import CatLib.FusionCategory.Frobenius.BlockDescent
public import CatLib.FusionCategory.Frobenius.CoordinateExtension
public import CatLib.FusionCategory.Frobenius.FrameEmbedding
import Mathlib.RingTheory.Valuation.Integral
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Uniform projections onto subobjects of words

In §7 of Hexagon 2612.01644v2, the two-sided trace estimate bounds the
morphism representing a functional of norm at most one. Postcompose this
morphism with a chosen map to the simple object and scale by the simple
dimension. Schur's lemma then gives the coordinate row. Summing the
corresponding rank-one maps gives an idempotent whose image is the chosen
subobject. The same constant works for all words and subobjects.

Only morphisms between words receive norms. The subobject and the simple
objects themselves need not be words.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits FusionCenter Semisimple
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
  {v : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p v)
  {A B G W X U : C}

omit [IsAlgClosed k] in
include t in
/-- Test addition on scalar multiples of the identity of the unit. -/
theorem norm_nonarchimedean : IsNonarchimedean v := by
  intro a b
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have e := t.norm_id s.unit (id_nonzero (𝟙_ C))
  have h := t.norm.add_le s.unit s.unit (a • 𝟙 (𝟙_ C)) (b • 𝟙 (𝟙_ C))
  simpa only [← add_smul, t.norm_scalar s.unit s.unit, e, mul_one] using h

include t in
/-- Pivotal dimensions are integral, so multiplying a row by the simple
dimension does not increase its norm. -/
theorem simple_dimension_le (X : C) : v (pivotalDimension k p X) ≤ 1 := by
  let w : Valuation k ℝ≥0 := {
    toFun := v
    map_zero' := map_zero v
    map_one' := map_one v
    map_mul' := map_mul v
    map_add_le_max' := t.norm_nonarchimedean }
  exact (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp
    ((pivotalDimension_isIntegral k p X).tower_top (A := w.integer))

/-- A contractive functional on maps between words has a representing
row with the uniform constant of the reverse trace estimate. -/
theorem exists_bounded_trace_row (ha : Word A) (hb : Word B)
    (L : (A ⟶ B) →ₗ[k] k) (hL : ∀ f, v (L f) ≤ t.norm.size f) :
    ∃ g : B ⟶ A, t.norm.size g ≤ t.K ^ 33 ∧
      ∀ f : A ⟶ B, comparisonTrace k p.iso A (f ≫ g) = L f := by
  obtain ⟨g, hg⟩ := BlockNorm.exists_trace_test p L
  refine ⟨g, ?_, hg⟩
  by_cases hz : g = 0
  · rw [hz, t.norm.zero hb ha]
    exact bot_le
  obtain ⟨f, hf, h⟩ := t.norm_test hb ha g hz
  rw [comparisonTrace_cyclic, hg] at h
  exact le_of_mul_le_mul_right (h.trans (mul_le_mul_right (hL f) _)) hf

omit [IsAlgClosed k] in
/-- Regard the column space of a subobject as maps between words. -/
def wordColumn (k : Type*) [Field k] {D : Type*} [Category* D] [FusionCategory k D]
    {G X U W : D} (u : G ⟶ X) (i : U ⟶ W) : (X ⟶ U) →ₗ[k] (G ⟶ W) :=
  (Linear.leftComp k W u).comp (Linear.rightComp k X i)

omit [IsAlgClosed k] in
theorem wordColumn_injective (u : G ⟶ X) [Epi u] (i : U ⟶ W) [Mono i] :
    Function.Injective (wordColumn k u i) :=
  fun _ _ h => (cancel_mono i).mp ((cancel_epi u).mp h)

/-- A contractive functional for the auxiliary norm `q` has a representing
row with controlled composition in the normalized norm. -/
def TraceCost (q : (G ⟶ W) → ℝ≥0) (R : ℝ≥0) : Prop :=
  ∀ M : (G ⟶ W) →ₗ[k] k, (∀ y, v (M y) ≤ q y) → ∃ g : W ⟶ G,
    (∀ f : G ⟶ W, t.norm.size (g ≫ f) ≤ R * q f) ∧
    ∀ f : G ⟶ W, comparisonTrace k p.iso G (f ≫ g) = M f

theorem traceCost_norm (hg : Word G) (hw : Word W) :
    t.TraceCost (fun y : G ⟶ W => t.norm.size y) (t.K ^ 33) := by
  intro M hm
  obtain ⟨g, hg', ht⟩ := t.exists_bounded_trace_row hg hw M hm
  exact ⟨g, fun f => (t.norm.comp_le hw hg hw g f).trans (mul_le_mul_left hg' _), ht⟩

/-- Work in block coordinates until the row is composed with a column.
Only one normalization loss is needed. -/
theorem traceCost_block (hg : Word G) (hw : Word W) :
    t.TraceCost (fun y : G ⟶ W => t.b y) (t.K ^ 18) := by
  intro M hm
  obtain ⟨g, ht⟩ := BlockNorm.exists_trace_test p M
  have hg' : t.b g ≤ t.K := by
    by_cases hz : g = 0
    · rw [hz, t.zero hw hg]
      exact bot_le
    obtain ⟨f, hf, h⟩ := t.test hw hg g hz
    rw [comparisonTrace_cyclic, ht] at h
    exact le_of_mul_le_mul_right (h.trans (mul_le_mul_right (hm f) _)) hf
  refine ⟨g, fun f => (t.norm_le hw hw _).trans ?_, ht⟩
  calc
    _ ≤ t.K ^ 16 * (t.K * (t.K * t.b f)) :=
      mul_le_mul_right ((t.comp_le hw hg hw g f).trans
        (mul_le_mul_right (mul_le_mul_left hg' _) _)) _
    _ = _ := by simp only [← mul_assoc, ← pow_succ]

/-- Convert a contractive extension of a coordinate functional to a
composition-dual row. The estimate holds after appending any column. -/
theorem exists_coordinate_row_of_traceCost [Simple X] (hw : Word W)
    {Q : (G ⟶ W) → ℝ≥0} {R : ℝ≥0} (h : t.TraceCost Q R)
    (u : G ⟶ X) (i : U ⟶ W)
    (L : (X ⟶ U) →ₗ[k] k) (M : (G ⟶ W) →ₗ[k] k)
    (he : ∀ x, M (wordColumn k u i x) = L x) (hm : ∀ y, v (M y) ≤ Q y) :
    ∃ q : W ⟶ X, (∀ x : X ⟶ U, x ≫ i ≫ q = L x • 𝟙 X) ∧
      ∀ a : X ⟶ W, t.norm.size (q ≫ a) ≤ R * Q (u ≫ a) := by
  obtain ⟨g, hg', ht⟩ := h M hm
  let d := pivotalDimension k p X
  refine ⟨d • (g ≫ u), ?_, ?_⟩
  · intro x
    have tr : L x = simpleScalar k X (x ≫ i ≫ g ≫ u) * d := by
      rw [← he, ← ht]
      change comparisonTrace k p.iso G ((u ≫ x ≫ i) ≫ g) = _
      rw [Category.assoc, comparisonTrace_cyclic, Category.assoc, Category.assoc]
      exact quantumTrace_comp_simple k (X := X) (p.iso.app X) x (i ≫ g ≫ u)
    rw [tr, Linear.comp_smul, Linear.comp_smul, mul_comm _ d, mul_smul, simpleScalar_smul_id]
  · intro a
    rw [Linear.smul_comp, Category.assoc, t.norm_scalar hw hw]
    exact (mul_le_of_le_one_left bot_le (t.simple_dimension_le X)).trans
      (hg' _)

/-- Convert a contractive extension of a coordinate functional to a
composition-dual row. The estimate holds after appending any column. -/
theorem exists_bounded_coordinate_row [Simple X] (hg : Word G) (hw : Word W)
    (u : G ⟶ X) (i : U ⟶ W)
    (L : (X ⟶ U) →ₗ[k] k) (M : (G ⟶ W) →ₗ[k] k)
    (he : ∀ x, M (wordColumn k u i x) = L x) (hm : ∀ y, v (M y) ≤ t.norm.size y) :
    ∃ q : W ⟶ X, (∀ x : X ⟶ U, x ≫ i ≫ q = L x • 𝟙 X) ∧
      ∀ a : X ⟶ W, t.norm.size (q ≫ a) ≤ t.K ^ 33 * t.norm.size (u ≫ a) :=
  t.exists_coordinate_row_of_traceCost hw (t.traceCost_norm hg hw) u i L M he hm

/-- Assemble all coordinates for one simple class and recover its
isotypic projector upon restriction to the subobject. -/
theorem exists_isotypic_row_of_traceCost (a : SimpleClass C)
    (hw : Word W) {Q : (G ⟶ W) → ℝ≥0} {R : ℝ≥0} (h : t.TraceCost Q R)
    (u : G ⟶ a.rep) (i : U ⟶ W)
    {J : Type*} [Fintype J] (b : Module.Basis J k (a.rep ⟶ U))
    (hb : ∀ j, Q (wordColumn k u i (b j)) ≤ 1)
    (he : ∀ j, ∃ M : (G ⟶ W) →ₗ[k] k,
      (∀ x, M (wordColumn k u i x) = b.coord j x) ∧ ∀ y, v (M y) ≤ Q y) :
    ∃ r : W ⟶ U, i ≫ r = (simpleSupportProjector k (· = a)).app U ∧
      t.norm.size (r ≫ i) ≤ R := by
  choose M hM hM' using he
  choose q hq hq' using fun j =>
    t.exists_coordinate_row_of_traceCost hw h u i (b.coord j) (M j) (hM j) (hM' j)
  refine ⟨∑ j, q j ≫ b j, ?_, ?_⟩
  · rw [Preadditive.comp_sum]
    simp_rw [← Category.assoc i]
    simpa only [SimpleClass.of_rep] using
      isotypicProjector_of_dualBasis k b (fun j => i ≫ q j) (fun f j => hq j f)
  · rw [Preadditive.sum_comp]
    apply t.norm.sum_le hw hw
    intro j
    rw [Category.assoc]
    exact (hq' j (b j ≫ i)).trans (mul_le_of_le_one_right bot_le (hb j))

variable [Fintype (SimpleClass C)]

/-- The uniform projection estimate in multiplicative notation. The
columns have norm at most one and their coordinate functionals admit
contractive extensions. Both conditions hold for an orthonormal basis
with norm-preserving coordinate extensions. -/
theorem exists_projection_of_traceCost (hw : Word W) (i : U ⟶ W)
    (D : SimpleClass C → C) (u : ∀ a, D a ⟶ a.rep)
    (Q : ∀ a, (D a ⟶ W) → ℝ≥0) {R : ℝ≥0} (h : ∀ a, t.TraceCost (Q a) R)
    {J : SimpleClass C → Type*} [∀ a, Fintype (J a)] (b : ∀ a, Module.Basis (J a) k (a.rep ⟶ U))
    (hb : ∀ a j, Q a (wordColumn k (u a) i (b a j)) ≤ 1)
    (he : ∀ a j, ∃ M : (D a ⟶ W) →ₗ[k] k,
      (∀ x, M (wordColumn k (u a) i x) = (b a).coord j x) ∧ ∀ y, v (M y) ≤ Q a y) :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ R := by
  choose q hq hq' using fun a => t.exists_isotypic_row_of_traceCost a hw (h a) (u a) i (b a) (hb a) (he a)
  have hi : i ≫ (∑ a, q a) = 𝟙 U := by
    rw [Preadditive.comp_sum]
    simp_rw [hq]
    apply hom_ext_from_simple k
    intro a f
    rw [Preadditive.comp_sum]
    simp [comp_simpleSupportProjector]
  refine ⟨∑ a, q a, hi, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc i, hi, Category.id_comp]
  · rw [Preadditive.sum_comp]
    exact t.norm.sum_le hw hw _ _ _ hq'

/-- The uniform projection estimate in multiplicative notation. The
columns have norm at most one and their coordinate functionals admit
contractive extensions. Both conditions hold for an orthonormal basis
with norm-preserving coordinate extensions. -/
theorem exists_projection_of_columns (hw : Word W) (i : U ⟶ W)
    (D : SimpleClass C → C) (hd : ∀ a, Word (D a)) (u : ∀ a, D a ⟶ a.rep)
    {J : SimpleClass C → Type*} [∀ a, Fintype (J a)] (b : ∀ a, Module.Basis (J a) k (a.rep ⟶ U))
    (hb : ∀ a j, t.norm.size (wordColumn k (u a) i (b a j)) ≤ 1)
    (he : ∀ a j, ∃ M : (D a ⟶ W) →ₗ[k] k,
      (∀ x, M (wordColumn k (u a) i x) = (b a).coord j x) ∧ ∀ y, v (M y) ≤ t.norm.size y) :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ t.K ^ 33 :=
  t.exists_projection_of_traceCost hw i D u (fun _ y => t.norm.size y)
    (fun a => t.traceCost_norm (hd a) hw) b hb he

private theorem exists_projection_of_orth (hw : Word W) (i : U ⟶ W) [Mono i]
    (D : SimpleClass C → C) (u : ∀ a, D a ⟶ a.rep)
    [∀ a, Epi (u a)]
    (q : ∀ a, (D a ⟶ W) → ℝ≥0) {R : ℝ≥0} (h : ∀ a, t.TraceCost (q a) R)
    (orth : ∀ a, ∃ n, ∃ b : Module.Basis (Fin n) k (D a ⟶ W),
      ∀ y, q a y = Finset.univ.sup fun j => v (b.repr y j)) :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ R := by
  choose n b hb using orth
  let j (a : SimpleClass C) := wordColumn k (u a) i
  have hj (a : SimpleClass C) : Function.Injective (j a) := wordColumn_injective (u a) i
  choose m c hc using fun a =>
    orthonormal_of_injective v t.norm_nonarchimedean (q a) (b a) (hb a) (j a) (hj a)
  refine t.exists_projection_of_traceCost hw i D u q h c ?_ ?_
  · intro a l
    change q a (j a (c a l)) ≤ 1
    rw [hc]
    apply Finset.sup_le
    intro r _
    rw [Module.Basis.repr_self_apply]
    split <;> simp
  · intro a l
    apply extend_on_orthonormal v t.norm_nonarchimedean (q a) (b a) (hb a) (j a) (hj a)
    exact CoordinateExtension.coord_le v (fun x => q a (j a x)) (c a) (hc a) l

/-- The projection estimate for an arbitrary monomorphism into a word.
It suffices that the ambient Hom spaces from fixed word covers of the
simples have orthonormal bases. The restricted bases and extensions are
then constructed by elimination. -/
theorem exists_bounded_projection (hw : Word W) (i : U ⟶ W) [Mono i]
    (D : SimpleClass C → C) (hd : ∀ a, Word (D a)) (u : ∀ a, D a ⟶ a.rep)
    [∀ a, Epi (u a)]
    (orth : ∀ a, ∃ n, ∃ b : Module.Basis (Fin n) k (D a ⟶ W),
      ∀ y, t.norm.size y = Finset.univ.sup fun j => v (b.repr y j)) :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ t.K ^ 33 :=
  t.exists_projection_of_orth hw i D u (fun _ y => t.norm.size y)
    (fun a => t.traceCost_norm (hd a) hw) orth

/-- Uniform projection onto a subobject of a word from a coordinate
embedding for each ambient block norm. No orthonormal basis for the
normalized word norm is required. -/
theorem exists_projection_of_embedding (hw : Word W) (i : U ⟶ W) [Mono i]
    (D : SimpleClass C → C) (hd : ∀ a, Word (D a)) (u : ∀ a, D a ⟶ a.rep)
    [∀ a, Epi (u a)]
    (emb : ∀ a, ∃ n : ℕ, ∃ f : (D a ⟶ W) →ₗ[k] (Fin n → k),
      Function.Injective f ∧ ∀ x, t.b x = Finset.univ.sup fun j => v (f x j)) :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ t.K ^ 18 := by
  apply t.exists_projection_of_orth hw i D u (fun _ y => t.b y)
    (fun a => t.traceCost_block (hd a) hw)
  intro a
  obtain ⟨n, f, hf, hb⟩ := emb a
  let q (x : Fin n → k) := Finset.univ.sup fun j => v (x j)
  obtain ⟨m, b, h⟩ := orthonormal_of_injective v t.norm_nonarchimedean q
    (Pi.basisFun k (Fin n)) (fun y => by simp [q]) f hf
  exact ⟨m, b, fun y => (hb y).trans (h y)⟩

/-- Apply the bound to the word norm obtained from finite blocks.
For the coordinate construction in `WordFrame.coordinates` the equality
of the two block sizes holds by definition. -/
theorem exists_projection_of_frame {I : Type*} [Fintype I] {F : I → C}
    (frame : WordFrame Word F p v)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p v t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hw : Word W) (i : U ⟶ W) [Mono i]
    (D : SimpleClass C → C) (hd : ∀ a, Word (D a)) (u : ∀ a, D a ⟶ a.rep)
    [∀ a, Epi (u a)] :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ (r ≫ i) ≫ (r ≫ i) = r ≫ i ∧
      t.norm.size (r ≫ i) ≤ t.K ^ 18 := by
  apply t.exists_projection_of_embedding hw i D hd u
  intro a
  obtain ⟨n, f, hf, h⟩ := frame.exists_embedding t.norm_nonarchimedean ht (hd a) hw
  exact ⟨n, f, hf, fun x => (hb (hd a) hw x).trans (h x)⟩

end CatLib.Frobenius.WordCoordinates
