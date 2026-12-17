/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:12:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordProjection
public import CatLib.FusionCategory.Frobenius.SourceBasis

/-! # Bounded endomorphisms on the left of a tensor cut

Test endomorphisms on all simple columns with their block norms.
The resulting contractions are closed under composition, and their
word norms are uniformly bounded by the trace estimate. The bound is
independent of the word and of any chosen flag.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits FusionCenter Semisimple Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {v : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p v)
    {U W : C} {D : SimpleClass C → C} (u : ∀ a, D a ⟶ a.rep)

def ColumnContraction (e : W ⟶ W) : Prop :=
  ∀ a (x : a.rep ⟶ W), t.b (u a ≫ x ≫ e) ≤ t.b (u a ≫ x)

omit [IsAlgClosed k] in
theorem column_id : t.ColumnContraction u (𝟙 W) := by
  intro a x
  simp

omit [IsAlgClosed k] in
theorem ColumnContraction.comp {t : WordCoordinates s p v} {u : ∀ a, D a ⟶ a.rep}
    {e f : W ⟶ W} (he : t.ColumnContraction u e) (hf : t.ColumnContraction u f) :
    t.ColumnContraction u (e ≫ f) := by
  intro a x
  rw [← Category.assoc x]
  exact (hf a (x ≫ e)).trans (he a x)

variable [Fintype (SimpleClass C)] [∀ a, Epi (u a)]

def BlockBases (W : C) : Prop :=
  ∀ a, ∃ n, ∃ b : Basis (Fin n) k (D a ⟶ W), ∀ x, t.b x = Finset.univ.sup fun i => v (b.repr x i)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem column_basis (hb : t.BlockBases (D := D) W) (a : SimpleClass C) :
    ∃ m, ∃ b : Basis (Fin m) k (a.rep ⟶ W),
      ∀ x, t.b (u a ≫ x) = Finset.univ.sup fun i => v (b.repr x i) := by
  obtain ⟨n, b, hn⟩ := hb a
  exact orthonormal_of_injective v t.norm_nonarchimedean _ b hn (Linear.leftComp k W (u a))
    (fun _ _ h => (cancel_epi (u a)).mp h)

theorem column_bound (hd : ∀ a, Word (D a)) (hw : Word W) (hb : t.BlockBases (D := D) W)
    {e : W ⟶ W} (he : t.ColumnContraction u e) : t.norm.size e ≤ t.K ^ 18 := by
  choose n b h using t.column_basis u hb
  have hrow (a : SimpleClass C) (i : Fin (n a)) :
      ∃ q : W ⟶ a.rep, (∀ x : a.rep ⟶ W, x ≫ q = (b a).coord i x • 𝟙 _) ∧
        ∀ x : a.rep ⟶ W, t.norm.size (q ≫ x) ≤ t.K ^ 18 * t.b (u a ≫ x) := by
    obtain ⟨m, c, hc⟩ := hb a
    obtain ⟨M, hm, hm'⟩ := extend_on_orthonormal v t.norm_nonarchimedean _ c hc
      (Linear.leftComp k W (u a)) (fun _ _ h => (cancel_epi (u a)).mp h) ((b a).coord i)
      (CoordinateExtension.coord_le v _ (b a) (h a) i)
    simpa only [Category.id_comp] using t.exists_coordinate_row_of_traceCost hw
      (t.traceCost_block (hd a) hw) (u a) (𝟙 W) ((b a).coord i) M
      (by intro x; simpa only [wordColumn, LinearMap.comp_apply, Linear.rightComp_apply,
        Category.comp_id] using hm x) hm'
  choose q hq hq' using hrow
  have hi : ∑ a, ∑ i, q a i ≫ b a i = 𝟙 W := by
    have ha (a : SimpleClass C) : ∑ i, q a i ≫ b a i =
        (simpleSupportProjector k (· = a)).app W := by
      simpa only [SimpleClass.of_rep] using isotypicProjector_of_dualBasis k (b a) (q a)
        (fun x i => hq a i x)
    simp_rw [ha]
    apply hom_ext_from_simple k
    intro a f
    rw [Preadditive.comp_sum]
    simp [comp_simpleSupportProjector]
  conv_lhs => rw [← Category.id_comp e, ← hi, Preadditive.sum_comp]
  apply t.norm.sum_le hw hw
  intro a
  rw [Preadditive.sum_comp]
  apply t.norm.sum_le hw hw
  intro i
  rw [Category.assoc]
  have hle : t.b (u a ≫ b a i) ≤ 1 := by
    rw [h]
    apply Finset.sup_le
    intro j _
    rw [Basis.repr_self_apply]
    split <;> simp
  exact (hq' a i _).trans (mul_le_of_le_one_right bot_le ((he a _).trans hle))

end CatLib.Frobenius.WordCoordinates
