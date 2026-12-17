/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:32:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContextInsertion
public import CatLib.FusionCategory.Frobenius.DeterminantComparison
public import CatLib.FusionCategory.Dimension.RegularHom
import Mathlib.Tactic.Linarith

/-! # Total determinant change through the repeated pullback

For every outer context compare the same endpoint space at all
stages. A hypothetical gain on all scalar lifts forces the sum of
the middle defects to grow at least linearly in the number of slots.
No nonvanishing hypothesis on the outer factors is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates.Context
open CategoryTheory MonoidalCategory Limits Module ScalarLift
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {F : C ⥤ C} {c : t.Context F} {P B : C} {q : P ⟶ B}

namespace Stages

variable (a : c.Stages q)

theorem loss [IsSplitEpi q] {G : C ⥤ C} (adj : G ⊣ F) (hp : Word P) (hn : 𝟙 P ≠ 0)
    (n : ℕ) (j : SimpleClass C)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b b₀ : Basis ι k (j.rep ⟶ F.obj ((P ⊗ (Pᘁ : C)) ⊗ slots (T q) n)))
    (hb : ∀ x, coordSupNorm (realAbv w) b x = c.middleSize q n j x)
    (hs : SplitsSum (realAbv w) b₀
      (killed (k := k) q (tensorRight (slots (T q) n) ⋙ F) j.rep)
      (dualImage (k := k) q (tensorRight (slots (T q) n) ⋙ F) j.rep)) :
    detValue (realAbv w) (a.basis n j) (a.basis (n+1) j) ≤
      (FiltrationSquare.ofSubmodules (realAbv w) (realAbv_nonarchimedean t.norm_nonarchimedean)
        b b₀ _ _ hs).theta := by
  refine middle_loss q (adj.comp (tensorRightAdjunction (ᘁ(slots (T q) n)) (slots (T q) n)))
    _ (realAbv_nonarchimedean t.norm_nonarchimedean) _ _ b b₀ hn hs
    (tailMap (k := k) q F n j) ?_ ?_
  · intro x
    obtain ⟨y, he, hy⟩ := a.insert n j hp x
    exact ⟨y, he, by rw [hb]; exact hy⟩
  · intro y
    rw [hb]
    exact a.contract n j y

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

def change (n : ℕ) := ∑ j, fusionFPDim k j.rep *
  detValue (realAbv w) (a.basis n j) (a.basis (n+1) j)

theorem change_sum (n : ℕ) :
    ∑ i : Fin n, a.change i =
      (∑ j, fusionFPDim k j.rep * detValue (realAbv w) (a.basis 0 j) (a.basis 0 j)) -
      (∑ j, fusionFPDim k j.rep * detValue (realAbv w) (a.basis n j) (a.basis 0 j)) := by
  let v (m : ℕ) := ∑ j, fusionFPDim k j.rep * detValue (realAbv w) (a.basis m j) (a.basis 0 j)
  have he (m : ℕ) : a.change m = v m - v (m+1) := by
    unfold change v
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_sub, detValue_sub_eq]
  simp_rw [he]
  rw [← Finset.sum_range fun i => v i - v (i+1), Finset.sum_range_sub']

theorem change_lower {d : ℝ≥0} (hd : 0 < d) (h : t.Gain d (embed q) (ScalarLift.scalar q))
    (hp : Word P) (n : ℕ) (r : slots (P ⊗ (Pᘁ : C)) n ⟶ slots (T q) n)
    (he : repeatMap (embed q) n ≫ r = 𝟙 _)
    (hr : t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18) :
    (n * Real.log d - Real.log (t.K ^ 18 : ℝ≥0)) * fusionFPDim k (F.obj (𝟙_ C)) ≤
      ∑ i : Fin n, a.change i := by
  let b := t.K ^ 18
  have hb : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pow_pos (zero_lt_one.trans_le t.one_le) _)
  have hd' := NNReal.coe_pos.mpr hd
  have ht := weighted_detValue_le (realAbv w) (realAbv_nonarchimedean t.norm_nonarchimedean)
    (a.basis 0) (a.basis n) (a.basis 0) (fun j => fusionFPDim k j.rep)
    (fun j => (fusionFPDim_rep_pos k j).le) (Real.log b - n * Real.log d)
    (fun j x => by
      rw [Real.exp_sub, Real.exp_log hb, Real.exp_nat_mul, Real.exp_log hd',
        div_mul_eq_mul_div, le_div_iff₀' (pow_pos hd' _)]
      exact_mod_cast a.compare h hp n r he hr j x)
  have eq : fusionFPDim k (F.obj (𝟙_ C)) =
      ∑ j : SimpleClass C, fusionFPDim k j.rep * finrank k (j.rep ⟶ F.obj (𝟙_ C)) := by
    rw [fusionFPDim_sum_simples k]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Fintype.card_fin] at ht
  rw [a.change_sum, eq]
  change (_ - Real.log b) * _ ≤ _
  linarith

end Stages
end CatLib.Frobenius.WordCoordinates.Context
