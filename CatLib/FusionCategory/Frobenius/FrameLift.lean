/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:54:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutInitial

/-! # Scalar lifting from a word frame (Lemma 7.1)

A comparison at a single initial tensor cut suffices. For a proposed
gain choose the middle power first and iterate the refinement until
its upper bound contradicts the original nonnegative comparison.
-/

public section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits ScalarLift TensorCut
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p w)
    {I : Type*} [Fintype I] {F : I → C} {D : SimpleClass C → C} {B : C}

/-- A nonzero quotient has approximate scalar lifts at every scale.
No choices of paths, subquotient norms or endpoint bases are inputs. -/
theorem scalarLifts_of_frame (frame : WordFrame Word F p w)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p w t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hn : 𝟙 B ≠ 0) (hd : ∀ j, Word (D j)) (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)] :
    t.norm.HasScalarLifts B := by
  rw [t.scalarLifts_iff_no_gain]
  intro P hp q hq d gain
  by_contra! hd₁
  have hd₀ : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd₁)
  have hnp : 𝟙 P ≠ 0 := by
    intro he
    have heq : q = 0 := by simpa using congrArg (fun f => f ≫ q) he
    exact hn ((cancel_epi q).mp (by rw [Category.comp_id, comp_zero, heq]))
  let : IsSplitEpi q := ((IsMultifusionCategory.semisimple (k := k) P).quotient
    q (LocallyFinite.finite_length (k := k) B)).2
  let L := Real.log (t.K ^ 18 : ℝ≥0)
  obtain ⟨n, hx⟩ := exists_nat_gt (max (L / Real.log d) 0)
  have hn' : 0 < n := by exact_mod_cast (le_max_right _ _).trans_lt hx
  have hl : 0 < (n * Real.log d - L) / Family.factor k P n :=
    div_pos (sub_pos.mpr ((div_lt_iff₀ hd₀).mp ((le_max_left _ _).trans_lt hx)))
      (Family.factor_pos k hnp hn')
  obtain ⟨m,hm⟩ := exists_nat_gt (L / ((n * Real.log d - L) / Family.factor k P n))
  obtain ⟨r, he, hK⟩ := t.exists_repeated_projection frame ht hb hp q hn D hd u n
  have h := Family.upper_iterate hn hp hnp hc hr (zero_lt_one.trans hd₁) gain hn' r he hK m
  have hg := h.nonneg frame ht hb hc hr hd u (Family.mass_pos s hp hnp hn' m)
  exact ((div_lt_iff₀ hl).mp hm).not_ge (sub_nonneg.mp hg)

end CatLib.Frobenius.WordCoordinates
