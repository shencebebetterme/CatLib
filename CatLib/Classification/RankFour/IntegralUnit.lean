/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:17:59 +08:00
-/
module

public import CatLib.Classification.RankFour.Classification
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Pointed.Rank

/-! # Integral categories of rank four have a nontrivial invertible

For the rank-four part of Palcoux, *Grothendieck rings of complex fusion
categories, rank 5*, §11, Lemma 11.1 (pp. 20–21), we use the rank-four
classification. The global dimension bound puts every positive integral
dimension below seven. The equations below check the finite list of
possible dimension vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

private def dimensions (a b c : Fin 7) : Fin 4 → ℕ := ![1,a,b,c]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
private theorem test (m : Model) :
    ∀ a b c : Fin 7, let n := dimensions a b c
      (∀ i, 0 < n i) → (∀ i j, n i * n j = ∑ k, m.table i j k * n k) →
      ∃ i, i ≠ 0 ∧ n i = 1 := by
  cases m <;> decide +kernel

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem invertible_of_integer_dimensions (rank : Nat.card (SimpleClass C) = 4)
    (int : ∀ i : SimpleClass C, ∃ n : ℤ, fusionFPDim ℂ i.rep = n) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep := by
  obtain ⟨m,rep,_⟩ := classification_of_rank_four rank
  obtain ⟨e,h⟩ := rep.numbering
  have unit := (m.table_laws.simple_labels ℂ e h).1
  let := Fintype.ofEquiv _ e
  have small : ∑ i, fusionFPDim ℂ (e i).rep ^ 2 < 49 := by
    rw [← fusionGlobalFPDim_numbering ℂ e]
    have lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith [(rank_four_sharp_bounds rank).2.2.1]
  have bounded (i : Fin 4) : ∃ n : Fin 7, fusionFPDim ℂ (e i).rep = n.val := by
    obtain ⟨n,hn⟩ := int (e i)
    have p := fusionFPDim_rep_pos ℂ (e i)
    have u := (Finset.single_le_sum (f := fun j => fusionFPDim ℂ (e j).rep ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt small
    rw [hn] at p u
    have hi : n < 7 := by exact_mod_cast (show (n:ℝ) < 7 by nlinarith)
    have lo : 0 < n := by exact_mod_cast p
    exact ⟨⟨n.toNat,by omega⟩,hn.trans (by exact_mod_cast (Int.toNat_of_nonneg lo.le).symm)⟩
  choose w hw using bounded
  have one : (w 0).val = 1 := by
    have eq := hw 0
    rw [unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at eq
    exact_mod_cast eq.symm
  let n := dimensions (w 1) (w 2) (w 3)
  have en : ∀ i, (n i : ℝ) = fusionFPDim ℂ (e i).rep := by
    intro i
    rw [hw i]
    fin_cases i <;> simp [n,dimensions,one]
  obtain ⟨u,hu⟩ := m.table_laws.exists_dimensionCharacter
  have eu : u = (fun i => (n i : ℝ)) := by
    funext i
    rw [en,← categoryTable_fpDim ℂ e,h,hu.fpDim_eq]
  rw [eu] at hu
  obtain ⟨i,hne,hi⟩ := test m (w 1) (w 2) (w 3)
    (fun i => by exact_mod_cast hu.positive i)
    (fun i j => by exact_mod_cast hu.map_mul i j)
  change n i = 1 at hi
  exact ⟨e i,unit ▸ e.injective.ne hne,tensorInvertible_of_fusionFPDim_sq ℂ _ (by rw [← en,hi]; norm_num)⟩

end CatLib.RankFour
