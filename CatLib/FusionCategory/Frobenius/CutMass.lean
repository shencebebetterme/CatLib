/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:52:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutGrowth

/-! # Dimension bookkeeping for a family across one cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut.Family
open CategoryTheory MonoidalCategory Limits Module WordCoordinates
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {c : TensorCut C} {P : C} (z : Family Word)

def mass (c : TensorCut C) := ∑ i, fusionFPDim k (c.F.obj (z.X i ⊗ z.Y i))

def factor (P : C) (n : ℕ) :=
  ∑ m : Fin n, fusionFPDim k (P ⊗ (Pᘁ : C)) * fusionFPDim k (slots (P ⊗ (Pᘁ : C)) m)

omit [Fintype (SimpleClass C)] in
theorem factor_pos (hnp : 𝟙 P ≠ 0) {n : ℕ} (hn : 0 < n) : 0 < factor k P n := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Mono (η_ P (Pᘁ)) := (coevaluation_mono_evaluation_epi _ _ hnp).1
  have hx := fusionFPDim_pos_of_nonzero k (P ⊗ (Pᘁ : C)) fun hz =>
    Simple.not_isZero _ (IsZero.of_mono (η_ P (Pᘁ)) hz)
  have hs (m : ℕ) : 0 < fusionFPDim k (slots (P ⊗ (Pᘁ : C)) m) := by
    induction m with
    | zero =>
      change 0 < fusionFPDim k (𝟙_ C)
      rw [fusionFPDim_unit]
      exact one_pos
    | succ m ih =>
      change 0 < fusionFPDim k ((P ⊗ (Pᘁ : C)) ⊗ slots (P ⊗ (Pᘁ : C)) m)
      rw [fusionFPDim_tensor]
      exact mul_pos hx ih
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact Finset.sum_pos (fun m _ => mul_pos hx (hs m)) Finset.univ_nonempty

theorem mass_grow (h : Scales k c) (s : WordMoves Word) (hp : Word P) (n : ℕ) :
    (z.grow (k := k) s hp n).mass k c = factor k P n * z.mass k c := by
  unfold mass factor
  erw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change fusionFPDim k (c.F.obj ((P ⊗ z.X i) ⊗ (z.Y i ⊗ sectionWord (k := k) P m))) = _
  rw [h, h (z.X i ⊗ z.Y i)]
  simp only [sectionWord, fusionFPDim_tensor]
  ring

variable {k}

theorem cost_sub (v : AbsoluteValue k ℝ) (l d : ℝ) (b : z.Pairs k c) :
    z.cost v (l - d) b = z.cost v l b + d * z.mass k c := by
  unfold cost total mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fusionFPDim_sum_simples k (c.F.obj _), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [BasisPair.cost]
  ring

end CatLib.Frobenius.TensorCut.Family
