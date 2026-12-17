/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:53:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutMass

/-! # Iterating the gain across a single cut

A fixed positive endpoint loss decreases the upper bound per unit
of Frobenius-Perron dimension by a fixed positive amount at each
iteration. Every term in the auxiliary finite sum uses the same
sequence of intermediate quotient bases for the unfiltered word.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut.Family
open CategoryTheory MonoidalCategory Limits Module WordCoordinates ScalarLift
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {P B : C} {z : Family Word} {l : ℝ}

def seed (s : WordMoves Word) : Family Word where
  I := Unit
  finite := inferInstance
  X _ := 𝟙_ C
  Y _ := 𝟙_ C
  hx _ := s.unit
  hy _ := s.unit

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
def iterate (s : WordMoves Word) (hp : Word P) (n : ℕ) : ℕ → Family Word
  | 0 => seed s
  | m+1 => (iterate s hp n m).grow (k := k) s hp n

theorem mass_pos (s : WordMoves Word) (hp : Word P) (hnp : 𝟙 P ≠ 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < (iterate (k := k) s hp n m).mass k (start C) := by
  induction m with
  | zero =>
    change 0 < ∑ _ : Unit, fusionFPDim k ((𝟙_ C) ⊗ (𝟙_ C))
    simp [fusionFPDim_tensor]
  | succ m ih =>
    rw [iterate, mass_grow k _ Scales.start]
    exact mul_pos (factor_pos k hnp hn) ih

variable {q : P ⟶ B} [IsSplitEpi q] (hb : 𝟙 B ≠ 0)
    (hp : Word P) (hnp : 𝟙 P ≠ 0)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    {d : ℝ≥0} (hd : 0 < d) (h : t.Gain d (embed q) (ScalarLift.scalar q))
    {n : ℕ} (hn : 0 < n)
    (r : slots (P ⊗ (Pᘁ : C)) n ⟶ slots (T q) n)
    (he : repeatMap (embed q) n ≫ r = 𝟙 _)
    (hK : t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18)

include hb hnp hc hr hd h hn he hK

theorem Upper.grow (ih : z.Upper t l) :
    (z.grow (k := k) s hp n).Upper t
      (l - (n * Real.log d - Real.log (t.K ^ 18 : ℝ≥0)) / factor k P n) := by
  intro c hs a b ha
  have ex (i : z.I) : Nonempty ((tail a (s.tensor (z.hx i) (z.hy i))).Stages q) :=
    Context.stages _ q hb hp hc hr
  let e := fun i => Classical.choice (ex i)
  have hh := ih.all_middle hp q hb hnp hs hc hr e n ha
  rw [cost_sub, mass_grow k z hs, ← mul_assoc, div_mul_cancel₀ _ (factor_pos k hnp hn).ne']
  refine le_trans (add_le_add le_rfl ?_) hh
  rw [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hv := (e i).change_lower hd h hp n r he hK
  have eq := fusionFPDim_iso k (c.F.mapIso (λ_ (z.X i ⊗ z.Y i)))
  change _ * fusionFPDim k (c.F.obj ((𝟙_ C) ⊗ (z.X i ⊗ z.Y i))) ≤ _ at hv
  rwa [eq] at hv

theorem upper_iterate (m : ℕ) :
    (iterate (k := k) s hp n m).Upper t
      (Real.log (t.K ^ 18 : ℝ≥0) -
        m * ((n * Real.log d - Real.log (t.K ^ 18 : ℝ≥0)) / factor k P n)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact base _ t
  | succ m ih =>
    rw [iterate, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact ih.grow hb hp hnp hc hr hd h hn r he hK

end CatLib.Frobenius.TensorCut.Family
