/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:27:29 +08:00
-/
module

public import CatLib.FusionCategory.Braid.LargeMinor
public import CatLib.FusionCategory.Pointed.BraidImage

/-! # Property F from orthogonal level-two link entries -/

@[expose] public section
noncomputable section
namespace CatLib.Metaplectic
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter ArtinBraid
universe u
variable {C : Type u} [Category.{0} C] [BraidedFusionCategory ℂ C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The part of the level-two orthogonal table needed in the proof.
Here N is the orthogonal degree, a counts the selected invertibles,
and b counts the two-dimensional labels γ at positive multiples of s. -/
structure Table (C : Type u) [Category.{0} C] [BraidedFusionCategory ℂ C]
    (N a b s : ℕ) where
  ribbon : RibbonStructure C
  positive : PositiveRibbon ribbon
  nd : IsMugerNondegenerate C
  total : fusionGlobalFPDim (C := C) ℂ = 4 * N
  row : (Fin a ⊕ Fin b) ↪ SimpleClass C
  inv (i : Fin a) : fusionFPDim ℂ (row (.inl i)).rep = 1
  two (i : Fin b) : fusionFPDim ℂ (row (.inr i)).rep = 2
  upper (i j : Fin a) : ribbon.sMatrix ℂ (row (.inl i)) (row (.inl j)) = 1
  mixed (i : Fin a) (j : Fin b) : ribbon.sMatrix ℂ (row (.inl i)) (row (.inr j)) = 2
  lower (i j : Fin b) : ribbon.sMatrix ℂ (row (.inr i)) (row (.inr j)) =
    4 * (Real.cos (2 * (s * (i.val + 1 : ℝ)) * (s * (j.val + 1 : ℝ)) * Real.pi / N) : ℂ)

variable {N a b s : ℕ}

theorem Table.groupTheoretical (T : Table C N a b s) (int : IsIntegralFusion (C := C) ℂ)
    (hn : 0 < N) (step : N ∣ s ^ 2) (size : 2 * N ≤ (a + 4 * b) ^ 2) :
    IsGroupTheoreticalFusion ℂ C := by
  apply groupTheoretical_of_minor T.positive T.nd int T.row
  · rintro (i|i) (j|j)
    · simp [T.upper,T.inv]
    · simp [T.mixed,T.inv,T.two]
    · rw [sMatrix_swap]
      simp [T.mixed,T.inv,T.two]
    · obtain ⟨k,hk⟩ := step
      have eq : 2 * (s * (i.val + 1 : ℝ)) * (s * (j.val + 1 : ℝ)) * Real.pi / N =
          ((k * (i.val + 1) * (j.val + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [div_eq_iff (by positivity)]
        push_cast
        have h : (s : ℝ) ^ 2 = N * (k : ℝ) := by exact_mod_cast hk
        ring_nf
        rw [h]
        ring
      rw [T.lower,eq,Real.cos_nat_mul_two_pi]
      norm_num [T.two]
  · rw [T.total,Fintype.sum_sum_type]
    simp only [T.inv,T.two,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : 2 * (N : ℝ) ≤ ((a : ℝ) + 4 * b) ^ 2 := by exact_mod_cast size
    linarith

/-- Naidu–Rowell 3.3. For N = t² odd take 1, V and γ at multiples of t. -/
theorem typeB {t : ℕ} (odd : Odd t) (int : IsIntegralFusion (C := C) ℂ)
    (T : Table C (t ^ 2) 2 (t / 2) t) :
    IsGroupTheoreticalFusion ℂ C ∧ PropertyF C := by
  have gt := T.groupTheoretical int (pow_pos (Odd.pos odd) _) dvd_rfl (by
    obtain ⟨k,hk⟩ := odd
    rw [show t / 2 = k by omega,hk]
    nlinarith)
  exact ⟨gt,gt.propertyF⟩

/-- Naidu–Rowell 3.5. For r = x² take γ at multiples of 2x. The
additional invertibles U and U' are selected precisely for even x. -/
theorem typeD {x : ℕ} (pos : 0 < x) (int : IsIntegralFusion (C := C) ℂ)
    (T : Table C (2 * x ^ 2) (if x % 2 = 0 then 4 else 2) ((x - 1) / 2) (2 * x)) :
    IsGroupTheoreticalFusion ℂ C ∧ PropertyF C := by
  have gt := T.groupTheoretical int (by positivity) ⟨2,by ring⟩ (by
    rw [show (if x % 2 = 0 then 4 else 2) + 4 * ((x - 1) / 2) = 2 * x by split <;> omega]
    exact le_of_eq (by ring))
  exact ⟨gt,gt.propertyF⟩

end CatLib.Metaplectic
