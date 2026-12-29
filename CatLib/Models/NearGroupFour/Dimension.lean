/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:48:21 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Channels
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! # Positive dimensions of the two order-four near-group categories

The unique noninvertible simple has dimension 2 + 2√2. These formulas
apply to every realization with its specified numbering of the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour

private def coordinates (i : Label) : ℤ√2 :=
  if i = 4 then ⟨2,2⟩ else 1

def dimension (i : Label) : ℝ := if i = 4 then 2 + 2 * Real.sqrt 2 else 1

private theorem toReal (i : Label) :
    Zsqrtd.toReal (d := 2) (by decide) (coordinates i) = dimension i := by
  unfold dimension coordinates
  split <;> norm_num [Zsqrtd.toReal_apply]

variable (s : Shape)

theorem character : (RankFive.table (row s)).DimensionCharacter dimension := by
  constructor
  · intro i
    unfold dimension
    split <;> positivity
  have h : ∀ i j, coordinates i * coordinates j =
      ∑ k, ((RankFive.table (row s) i j k : ℕ) : ℤ√2) * coordinates k := by
    cases s <;> decide +kernel
  intro i j
  simpa only [map_mul, map_sum, map_natCast, toReal] using
    congrArg (Zsqrtd.toReal (d := 2) (by decide)) (h i j)

theorem global_dimension : (RankFive.table (row s)).globalFPDim = 16 + 8 * Real.sqrt 2 := by
  have h : ∑ i, coordinates i ^ 2 = (⟨16,8⟩ : ℤ√2) := by decide +kernel
  have hr := congrArg (Zsqrtd.toReal (d := 2) (by decide)) h
  rw [map_sum] at hr
  simp only [map_pow, toReal] at hr
  unfold FusionTable.globalFPDim
  simp_rw [(character s).fpDim_eq]
  simpa only [Zsqrtd.toReal_apply, Int.cast_ofNat] using hr

variable {s} (P : FusionTable.Realization ℂ (RankFive.table_laws (row s)))

theorem fp (i : Label) : fusionFPDim ℂ (P.identification.indices i).rep = dimension i := by
  rw [← categoryTable_fpDim ℂ P.identification.indices,
    (RankFive.table_laws (row s)).marking_table P.identification]
  exact (character s).fpDim_eq i

theorem global_fp : fusionGlobalFPDim (C := P.C) ℂ = 16 + 8 * Real.sqrt 2 := by
  rw [← categoryTable_globalFPDim ℂ P.identification.indices,
    (RankFive.table_laws (row s)).marking_table P.identification]
  exact global_dimension s

/-- Equal dimensions do not identify the two groups of invertible
objects. An equivalence forces the underlying registry entries to agree. -/
theorem shape_of_equivalent {t : Shape}
    (Q : FusionTable.Realization ℂ (RankFive.table_laws (row t)))
    (h : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : s = t := by
  obtain ⟨E,mon,add,lin⟩ := (TensorCategory.isTensorEquivalent_iff ℂ P.C Q.C).mp h
  let := Fintype.ofEquiv _ Q.identification.indices
  have iso := (categorification_iff_isomorphic ℂ Q.identification.indices
    (RankFive.table_laws (row s))).mp
      ⟨(RankFive.table_laws (row s)).mapMarking P.identification E⟩
  rw [Q.categoryTable_indices] at iso
  have inj : Function.Injective row := by
    rintro (_|_) (_|_) h <;> cases h <;> rfl
  exact inj (RankFive.eq_of_isomorphic iso)

end CatLib.NearGroupFour
