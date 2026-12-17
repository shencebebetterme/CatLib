/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:21:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutBasis

/-! # Uniform comparison throughout a tensor cut

Given a word frame, every pair of subquotients on opposite sides
of the cut has two attained induced norms. Their determinant difference
per dimension is bounded by the same constant, and the reference norm
splits left projections. The construction works for arbitrary outer
subquotients and for any isomorphism displaying the cut.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {U V S T L R Z : C}
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p w)
    {D : SimpleClass C → C} (u : ∀ a, D a ⟶ a.rep) [∀ a, Epi (u a)]

/-- The actual norm of a column, measured from a fixed word cover. -/
def columnSize (Z : C) (j : SimpleClass C) (z : j.rep ⟶ Z) := t.norm.size (u j ≫ z)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem column_laws (hz : Word Z) (j : SimpleClass C) (hj : Word (D j)) :
    UltrametricNormLaws w (t.columnSize u Z j) := by
  unfold columnSize
  constructor
  · intro z h
    exact t.norm.pos hj hz _ fun he => h ((cancel_epi (u j)).mp (by simpa using he))
  · intro c z
    rw [Linear.comp_smul, t.norm_scalar hj hz]
  · intro x y
    rw [Preadditive.comp_add]
    exact t.norm.add_le hj hz _ _

variable (i : S ⟶ U) (l : T ⟶ V) (a : S ⟶ L) (b : T ⟶ R) (e : Z ≅ L ⊗ R)
    (j : SimpleClass C)

/-- Both bases refer to the very same quotient of the same restriction. -/
structure CutPair where
  actual : Basis (Fin (finrank k (j.rep ⟶ Z))) k (j.rep ⟶ Z)
  reference : Basis (Fin (finrank k (j.rep ⟶ Z))) k (j.rep ⟶ Z)
  induced : CutInduced i l a b (t.columnSize u (U ⊗ V) j)
    (fun z => coordSupNorm (realAbv w) actual (z ≫ e.inv))
  inducedRef : CutInduced i l a b (t.cutSize u U V j)
    (fun z => coordSupNorm (realAbv w) reference (z ≫ e.inv))
  split : LeftSplit L R (fun z : j.rep ⟶ L ⊗ R => coordSupNorm (realAbv w) reference (z ≫ e.inv))
  nonneg : 0 ≤ detValue (realAbv w) actual reference
  upper : detValue (realAbv w) actual reference ≤
    Real.log (t.K ^ 18 : ℝ≥0) * finrank k (j.rep ⟶ Z)

variable [IsSplitMono i] [IsSplitMono l] [IsSplitEpi a] [IsSplitEpi b]

theorem cut_pair (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hd : ∀ j, Word (D j)) (hu : Word U) (hv : Word V) (hb : t.BlockBases (D := D) U) :
    Nonempty (t.CutPair u i l a b e j) := by
  obtain ⟨d, h⟩ := CutInduced.basis hc hr
    (t.column_laws u (s.tensor hu hv) j (hd j)) i l a b e
  obtain ⟨d₀, h₀⟩ := CutInduced.basis hc hr (t.cut_laws u hd hu hv hb j) i l a b e
  have hs : LeftSplit U V (t.cutSize u U V j) := by
    intro H f hf
    obtain ⟨r, hfr, hle⟩ := t.cut_projection u hd hu hv hb f
    exact ⟨r, hfr, hle j⟩
  have hK : 0 < t.K ^ 18 := pow_pos (zero_lt_one.trans_le t.one_le) _
  obtain ⟨hn, hle⟩ := CutInduced.width t.norm_nonarchimedean h h₀ hK
    (t.cut_compare u hd hu hv hb j)
  exact ⟨d, d₀, h, h₀, hs.induced h₀, hn, by simpa only [Fintype.card_fin] using hle⟩

theorem cut_pair_of_frame {I : Type*} [Fintype I] {F : I → C}
    (frame : WordFrame Word F p w)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p w t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hd : ∀ j, Word (D j)) (hu : Word U) (hv : Word V) :
    Nonempty (t.CutPair u i l a b e j) :=
  t.cut_pair u i l a b e j hc hr hd hu hv (t.blockBases_of_frame frame ht hb hu hd)

end CatLib.Frobenius.WordCoordinates
