/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:59 +08:00
-/
module

public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Dimension.RegularMatrix

/-!
# Integral rank-four fusion tables of dimensions ten and twelve

The sum of squares determines the simple dimensions, up to exchanging
the three nonunit labels. In each of the two duality normal forms the
remaining equations for multiplicities are then linear over the integers.
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
open scoped Classical

private def groupRow (n : ℕ) : Model := if n = 10 then .repD10 else .repA4
private def firstDim (n : ℕ) : ℕ := if n = 10 then 1 else 3
private def otherDim (n : ℕ) : ℕ := if n = 10 then 2 else 1
private def groupDims (n : ℕ) : Fin 4 → ℕ := ![1,firstDim n,otherDim n,otherDim n]

private lemma ordered_dims {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ord : n = 10 ∨ n = 12) (eq : 1 + a^2 + b^2 + c^2 = n) :
    (a = firstDim n ∧ b = otherDim n ∧ c = otherDim n) ∨
    (b = firstDim n ∧ a = otherDim n ∧ c = otherDim n ∧ b ≠ c) ∨
    (c = firstDim n ∧ b = otherDim n ∧ a = otherDim n ∧ b ≠ c) := by
  have le : n ≤ 12 := by omega
  have h (x : ℕ) (hx : x^2 ≤ n) : x ≤ 3 := by
    by_contra! g
    have : 4 ≤ x := g
    nlinarith only [this,hx,le]
  have a3 := h a (by omega)
  have b3 := h b (by omega)
  have c3 := h c (by omega)
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    rcases ord with rfl|rfl <;> first | contradiction | (norm_num [firstDim,otherDim] at eq ⊢)

private lemma solve_table {n : ℕ} (ord : n = 10 ∨ n = 12) (t : FusionTable 4)
    (form : t = selfDualPresentation t ∨ t = dualPairPresentation t)
    (mul : ∀ i j, groupDims n i * groupDims n j = ∑ k, t i j k * groupDims n k) :
    t = (groupRow n).table := by
  have xx := mul 1 1
  have xy := mul 1 2
  have xz := mul 1 3
  have yy := mul 2 2
  have yz := mul 2 3
  have zz := mul 3 3
  clear mul
  rcases form with h|h <;> rw [h] at xx xy xz yy yz zz ⊢ <;>
    rcases ord with rfl|rfl <;>
    simp [groupDims,firstDim,otherDim,selfDualPresentation,dualPairPresentation,
      selfDualTable,dualPairTable,Matrix.cons_val,Fin.sum_univ_four] at xx xy xz yy yz zz <;>
    first | omega | (
      simp only [groupRow,Model.table,selfDualPresentation,dualPairPresentation,
        show (12:ℕ) ≠ 10 by decide,ite_true,ite_false]
      congr 1 <;> omega)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 4) (integral : IsIntegralFusion (C := C) ℂ)
include rank integral

private lemma small_group_table {n : ℕ} (ord : n = 10 ∨ n = 12)
    (mass : fusionGlobalFPDim (C := C) ℂ = n) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = (groupRow n).table := by
  let := SimpleClass.fintype ℂ C
  have nat (i : SimpleClass C) : ∃ a : ℕ, fusionFPDim ℂ i.rep = a := by
    obtain ⟨a,ha⟩ := integral i.rep
    have nonneg : 0 ≤ a := by exact_mod_cast (fusionFPDim_rep_pos ℂ i).le.trans_eq ha
    exact ⟨a.toNat,ha.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg nonneg])⟩
  choose d eq using nat
  have pos (i : SimpleClass C) : 0 < d i := by
    exact_mod_cast (fusionFPDim_rep_pos ℂ i).trans_eq (eq i)
  obtain ⟨e,hu,hd⟩ := category_number_duality ℂ (C := C) (by rwa [← Nat.card_eq_fintype_card])
  have unit : d (e 0) = 1 := by
    have h := eq (e 0)
    rw [hu,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at h
    rw [hu]
    exact_mod_cast h.symm
  have sum : 1 + d (e 1) ^ 2 + d (e 2) ^ 2 + d (e 3) ^ 2 = n := by
    rw [fusionGlobalFPDim_numbering ℂ e,Fin.sum_univ_four] at mass
    simp only [eq,unit,Nat.cast_one,one_pow] at mass
    exact_mod_cast mass
  have ordered (i : Fin 4) (pair : d (e 2) ≠ d (e 3)) :
      ∀ j, fusionDualClass ℂ ((Equiv.swap 1 i).trans e j) = (Equiv.swap 1 i).trans e j := by
    rcases hd with sd|dual
    · exact fun j => sd _
    · apply False.elim
      apply pair
      have k := fpDim_dualClass ℂ (e 2)
      simp only [dual,eq] at k
      change (d (e 3) : ℝ) = (d (e 2) : ℝ) at k
      exact_mod_cast k.symm
  have chosen : ∃ f : Fin 4 ≃ SimpleClass C,
      (categoryTable ℂ f = selfDualPresentation (categoryTable ℂ f) ∨
       categoryTable ℂ f = dualPairPresentation (categoryTable ℂ f)) ∧
      ∀ i, d (f i) = groupDims n i := by
    rcases ordered_dims (pos _) (pos _) (pos _) ord sum with
      ⟨hx,hy,hz⟩|⟨hx,hy,hz,pair⟩|⟨hx,hy,hz,pair⟩
    · refine ⟨e,hd.imp (category_selfDual_normal_form ℂ e hu)
        (category_dualPair_normal_form ℂ e hu),?_⟩
      intro i
      fin_cases i <;> first | exact unit | exact hx | exact hy | exact hz
    · refine ⟨(Equiv.swap 1 2).trans e,.inl
        (category_selfDual_normal_form ℂ _ hu (ordered 2 pair)),?_⟩
      intro i
      fin_cases i <;> first | exact unit | exact hx | exact hy | exact hz
    · refine ⟨(Equiv.swap 1 3).trans e,.inl
        (category_selfDual_normal_form ℂ _ hu (ordered 3 pair)),?_⟩
      intro i
      fin_cases i <;> first | exact unit | exact hx | exact hy | exact hz
  obtain ⟨f,form,de⟩ := chosen
  refine ⟨f,solve_table ord _ form ?_⟩
  intro i j
  have fp := fpDim_mul_simple ℂ (f i) (f j)
  rw [← f.sum_comp] at fp
  change ∑ k, (categoryTable ℂ f i j k : ℝ) * fusionFPDim ℂ (f k).rep =
    fusionFPDim ℂ (f i).rep * fusionFPDim ℂ (f j).rep at fp
  simp only [eq,de] at fp
  exact_mod_cast fp.symm

/-- Every integral rank-four category of FP dimension ten has the
dihedral representation table. -/
theorem table_of_integral_ten (mass : fusionGlobalFPDim (C := C) ℂ = 10) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = Model.repD10.table :=
  small_group_table rank integral (n := 10) (.inl rfl) (by norm_num; exact mass)

/-- Every integral rank-four category of FP dimension twelve has the
alternating representation table. -/
theorem table_of_integral_twelve (mass : fusionGlobalFPDim (C := C) ℂ = 12) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = Model.repA4.table :=
  small_group_table rank integral (n := 12) (.inr rfl) (by norm_num; exact mass)

end CatLib.RankFour
