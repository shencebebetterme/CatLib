/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:14:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LeftProjection
public import CatLib.FusionCategory.Frobenius.UltrametricBasis

/-! # A reference norm for one cut of a word

Take the supremum after applying any simple-column contraction to the
left word. The identity gives one comparison and the uniform bound
on these endomorphisms gives the other. Closure under composition makes
all the left projections contractive for the reference norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {U V : C}
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p w)
    {D : SimpleClass C → C} (u : ∀ a, D a ⟶ a.rep) [∀ a, Epi (u a)]

def cutSize (U V : C) (j : SimpleClass C) (x : j.rep ⟶ U ⊗ V) : ℝ≥0 :=
  ⨆ e : {f : U ⟶ U // t.ColumnContraction u f}, t.norm.size (u j ≫ x ≫ e.val ▷ V)

variable (hd : ∀ a, Word (D a)) (hu : Word U) (hv : Word V) (hb : t.BlockBases (D := D) U)
    (j : SimpleClass C)

include hd hu hv hb

theorem cut_term_le (x : j.rep ⟶ U ⊗ V) {e : U ⟶ U} (he : t.ColumnContraction u e) :
    t.norm.size (u j ≫ x ≫ e ▷ V) ≤ t.norm.size (u j ≫ x) * t.K ^ 18 := by
  rw [← Category.assoc]
  have h := s.tensor hu hv
  refine (t.norm.comp_le (hd j) h h _ _).trans (mul_le_mul_right ?_ _)
  rw [← tensorHom_id, t.norm.tensor_eq hu hu hv hv]
  exact (mul_le_of_le_one_right bot_le (t.norm.id_le hv)).trans (t.column_bound u hd hu hb he)

theorem cut_term (x : j.rep ⟶ U ⊗ V) {e : U ⟶ U} (he : t.ColumnContraction u e) :
    t.norm.size (u j ≫ x ≫ e ▷ V) ≤ t.cutSize u U V j x := by
  unfold cutSize
  refine le_ciSup (f := fun f : {f : U ⟶ U // t.ColumnContraction u f} =>
    t.norm.size (u j ≫ x ≫ f.val ▷ V)) ?_ ⟨e, he⟩
  exact ⟨_, Set.forall_mem_range.mpr fun f => t.cut_term_le u hd hu hv hb j x f.property⟩

theorem cut_compare (x : j.rep ⟶ U ⊗ V) :
    t.norm.size (u j ≫ x) ≤ t.cutSize u U V j x ∧
      t.cutSize u U V j x ≤ t.norm.size (u j ≫ x) * t.K ^ 18 := by
  constructor
  · simpa only [id_whiskerRight, Category.comp_id] using
      t.cut_term u hd hu hv hb j x (t.column_id u)
  · exact ciSup_le' fun f => t.cut_term_le u hd hu hv hb j x f.property

theorem cut_contract {e : U ⟶ U} (he : t.ColumnContraction u e) (x : j.rep ⟶ U ⊗ V) :
    t.cutSize u U V j (x ≫ e ▷ V) ≤ t.cutSize u U V j x := by
  apply ciSup_le'
  intro f
  rw [Category.assoc x, ← comp_whiskerRight]
  exact t.cut_term u hd hu hv hb j x (he.comp f.property)

theorem cut_laws : UltrametricNormLaws w (t.cutSize u U V j) := by
  have h := s.tensor hu hv
  constructor
  · intro x hx
    refine lt_of_lt_of_le (t.norm.pos (hd j) h _ ?_) (t.cut_compare u hd hu hv hb j x).1
    exact fun he => hx ((cancel_epi (u j)).mp (by simpa using he))
  · intro c x
    unfold cutSize
    rw [NNReal.mul_iSup]
    apply iSup_congr
    intro e
    rw [Linear.smul_comp, Linear.comp_smul, t.norm_scalar (hd j) h]
  · intro x y
    apply ciSup_le'
    intro e
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact (t.norm.add_le (hd j) h _ _).trans
      (max_le_max (t.cut_term u hd hu hv hb j x e.property)
        (t.cut_term u hd hu hv hb j y e.property))

theorem cut_projection {S : C} (i : S ⟶ U) [Mono i] :
    ∃ r : U ⟶ S, i ≫ r = 𝟙 S ∧ ∀ (j : SimpleClass C) (x : j.rep ⟶ U ⊗ V),
      t.cutSize u U V j (x ≫ (r ≫ i) ▷ V) ≤ t.cutSize u U V j x := by
  obtain ⟨r, hr, he⟩ := t.left_projection u hb i
  exact ⟨r, hr, fun j => t.cut_contract u hd hu hv hb j he⟩

end CatLib.Frobenius.WordCoordinates
