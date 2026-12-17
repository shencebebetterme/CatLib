/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:54:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutIterate
import all CatLib.NumberTheory.UltrametricDeterminant

/-! # Testing a uniform bound at the original cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut.Family
open CategoryTheory MonoidalCategory Limits Module WordCoordinates
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {I : Type*} [Fintype I] {F : I → C} (frame : WordFrame Word F p w)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p w t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    {D : SimpleClass C → C} (hd : ∀ j, Word (D j)) (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)]

include ht hb hc hr

theorem initial (z : Family Word) :
    ∃ b : z.Pairs k (start C), z.Valid (c := start C) (t.initialContext u hd) b := by
  have ex (i : z.I) (j : SimpleClass C) :
      ∃ b : Pair k (start C) (z.X i) (z.Y i) j, Fits (c := start C) (t.initialContext u hd) b := by
    have hx := z.hx i
    have hy := z.hy i
    have hz := t.blockBases_of_frame frame ht hb hx hd
    obtain ⟨a,ha⟩ := (t.column_laws u (s.tensor hx hy) j (hd j)).orthonormal_finrank hc (fun _ => hr _)
    obtain ⟨b,hb⟩ := (t.cut_laws u hd hx hy hz j).orthonormal_finrank hc (fun _ => hr _)
    have he (x) : coordSupNorm (realAbv w) b x = t.cutSize u (z.X i) (z.Y i) j x := (hb x).symm
    have hf (x) : coordSupNorm (realAbv w) a x = t.norm.size (u j ≫ x) := (ha x).symm
    refine ⟨⟨a,b⟩, fun x => hf x, ?_, ?_⟩
    · intro x
      change coordSupNorm (realAbv w) a x ≤ coordSupNorm (realAbv w) b x ∧
        coordSupNorm (realAbv w) b x ≤ coordSupNorm (realAbv w) a x * _
      rw [he, hf]
      exact t.cut_compare u hd hx hy hz j x
    · intro H f h
      obtain ⟨r, er, eh⟩ := t.cut_projection u hd hx hy hz f
      refine ⟨r,er,fun x => ?_⟩
      change coordSupNorm (realAbv w) b ((x ≫ (r ≫ f) ▷ (z.Y i)) ≫ 𝟙 _) ≤
        coordSupNorm (realAbv w) b (x ≫ 𝟙 _)
      rw [Category.comp_id, Category.comp_id, he, he]
      exact eh j x
  choose b h using ex
  exact ⟨b,h⟩

include hd u in
theorem Upper.nonneg {z : Family Word} {l : ℝ} (h : z.Upper t l)
    (hz : 0 < z.mass k (start C)) : 0 ≤ l := by
  obtain ⟨b, he⟩ := initial frame ht hb hc hr hd u z
  have hle := h _ Scales.start _ b he
  have h₀ : 0 ≤ z.cost (realAbv w) 0 b := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (fusionFPDim_rep_pos k j).le
      ((he i j).width.bounds (realAbv_nonarchimedean t.norm_nonarchimedean)
        (pow_pos (zero_lt_one.trans_le t.one_le) _)).1
  have hh := z.cost_sub (realAbv w) l l b
  rw [sub_self] at hh
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ l * z.mass k (start C)) hz

end CatLib.Frobenius.TensorCut.Family
