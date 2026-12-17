/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.FourCategory
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PivotSearch

/-! # Placing the actual pivot multiplicities in the finite search -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction FourPivot Finset
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (d : FourPivot) (hm : h.m = d.m)
local notation "u₀" => fusionUnitClass (C := C) ℂ

def column (i : SimpleClass C) : Column :=
  ⟨h.pivot d i 0,h.pivot d i 1,h.pivot d i 2,h.pivot d i 3⟩

include hm in
theorem column_indicator (i : SimpleClass C) (hi : i ≠ u₀) :
    secondIndicator h.p i.rep = ((h.column d i).sign d : ℂ) := by
  rw [h.pivot_indicator d hm i hi, Fin.sum_univ_four]
  cases d <;> simp [FourPivot.indicator, column, Column.sign]; ring

include hm in
theorem column_dimension (i : SimpleClass C) (hi : i ≠ u₀) :
    fusionFPDim ℂ i.rep =
      ((h.column d i).dim d).1 + ((h.column d i).dim d).2 * φ := by
  rw [h.pivot_dim d hm i hi, Fin.sum_univ_four]
  have s := h.pivot_inequality d hm i hi
  cases d
  · simp [a,b,column,Column.dim]
    ring
  · simp [a,b,column,Column.dim,Nat.cast_sub (show h.pivot .regular i 1 ≤
      h.pivot .regular i 0 + h.pivot .regular i 2 + h.pivot .regular i 3 by omega)]
    ring

include hm in
theorem column_dual (i : SimpleClass C) (hi : i ≠ u₀) (hz : (h.column d i).sign d = 0) :
    fusionDualClass ℂ i ≠ u₀ ∧ fusionDualClass ℂ i ≠ i ∧
      h.column d (fusionDualClass ℂ i) = h.column d i := by
  let := SimpleClass.fintype ℂ C
  let j := fusionDualClass ℂ i
  let e : j.rep ≅ i.repᘁ := @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual ℂ i.rep)
  have ne : j ≠ i := by
    intro hj
    have sign := secondIndicator_selfDual h.p i.rep (eqToIso (congrArg SimpleClass.rep hj.symm) ≪≫ e)
    simp [h.column_indicator d hm i hi, hz] at sign
  have dz : secondIndicator h.p j.rep = 0 := by
    apply secondIndicator_of_not_selfDual
    rintro ⟨f⟩
    have eq : fusionDualClass ℂ j = j := by
      let := simple_rightDual ℂ j.rep
      exact (SimpleClass.of_eq_iff.mpr ⟨f.symm⟩).trans (SimpleClass.of_rep _)
    exact ne (eq.symm.trans (fusionDualClass_involutive ℂ i))
  have nj : j ≠ u₀ := by
    intro z
    rw [z, secondIndicator_iso h.p (fusionUnitClassRepIso ℂ), secondIndicator_unit] at dz
    exact one_ne_zero dz
  have q (r : Fin 4) : h.pivot d j r = h.pivot d i r :=
    (Linear.homCongr ℂ e (h.selfDual (d.label r)).some).finrank_eq.trans
      (FusionCenter.rightDual_hom_finrank ℂ i.rep (h.X (d.label r)))
  exact ⟨nj,ne,by change h.column d j = _; simp only [column,q]⟩

variable [Fintype (SimpleClass C)]
local notation "I" => Finset.univ.erase u₀

private theorem parity {ι : Type*} (F : Finset ι) (s t : ι → ℕ)
    (ss : ∑ i ∈ F, s i * s i = 4) (st : ∑ i ∈ F, s i * t i = 3) (i : ι) (hi : i ∈ F) :
    s i ≤ 1 := by
  classical
  by_contra! h
  rw [← sum_erase_add _ _ hi] at ss st
  have bound : s i * s i ≤ 4 := by omega
  have si : s i = 2 := by nlinarith
  rw [si] at ss st
  have z : ∀ j ∈ F.erase i, s j = 0 := by
    intro j hj
    have b := single_le_sum (f := fun j => s j*s j) (fun _ _ => Nat.zero_le _) hj
    nlinarith
  rw [sum_eq_zero (fun j hj => by rw [z j hj, zero_mul])] at st
  omega

include hm in
theorem column_ok (i : SimpleClass C) (hi : i ≠ u₀) : (h.column d i).Ok d := by
  have sign := secondIndicator_simple h.p i.rep
  rw [h.column_indicator d hm i hi] at sign
  have ok : -1 ≤ (h.column d i).sign d ∧ (h.column d i).sign d ≤ 1 := by
    rcases sign with a|a|a <;> have := congrArg Complex.re a <;> simp at this <;>
      norm_cast at this <;> omega
  have sq (r s) : h.pivot d i r * h.pivot d i s ≤ d.gram r s := by
    rw [← h.pivot_gram d hm]
    exact single_le_sum (f := fun i => h.pivot d i r * h.pivot d i s)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hi,mem_univ i⟩)
  have sm : ∀ r s, d.gram r s ≤ 31 := by cases d <;> decide
  have small (r) : h.pivot d i r ≤ 5 := by nlinarith [(sq r r).trans (sm r r)]
  refine ⟨?_,small 2,small 3,?_,ok⟩
  · cases d
    · have rr : h.pivot .eight i 0 * h.pivot .eight i 0 ≤ 1 := sq 0 0
      have rs : h.pivot .eight i 0 * h.pivot .eight i 1 ≤ 0 := sq 0 1
      have ss : h.pivot .eight i 1 ≤ 1 := parity I (fun i => h.pivot .eight i 1)
        (fun i => h.pivot .eight i 3) (h.pivot_gram .eight hm 1 1) (h.pivot_gram .eight hm 1 3)
        i (mem_erase.mpr ⟨hi,mem_univ i⟩)
      change h.pivot .eight i 0 + h.pivot .eight i 1 ≤ 1
      nlinarith
    · rw [Column.sign] at ok
      exact_mod_cast ok.2
  · change 0 < h.pivot d i 0 + h.pivot d i 2 + h.pivot d i 3
    by_contra! z
    have := h.pivot_inequality d hm i hi
    obtain ⟨j,hj⟩ := h.dominant i
    change 0 < coeff (h.e j) i at hj
    have q := h.pivot_span d hm j i hi
    rw [Fin.sum_univ_four, show h.pivot d i 0 = 0 by omega,show h.pivot d i 1 = 0 by omega,
      show h.pivot d i 2 = 0 by omega,show h.pivot d i 3 = 0 by omega] at q
    simp [Nat.ne_of_gt hj] at q

include hm in
theorem spectrum :
    ∃ L ∈ profiles d, ∀ f : Column → ℕ, (L.map f).sum = ∑ i ∈ I, f (h.column d i) := by
  have ok : ∀ i ∈ I, (h.column d i).Ok d := fun i hi => h.column_ok d hm i (mem_erase.mp hi).1
  apply in_profiles d (h.column d) (fusionDualClass_involutive ℂ) I ok
  · intro i hi count
    have sig : (h.column d i).sign d = 0 := by
      unfold Column.count at count
      split at count
      · rename_i g
        simp only [Bool.and_eq_true,beq_iff_eq] at g
        rw [g.1,Column.sign]
        exact_mod_cast (g.1 ▸ g.2 : (h.column .regular i).r + (h.column .regular i).s = 0)
      contradiction
    obtain ⟨a,b,c⟩ := h.column_dual d hm i (mem_erase.mp hi).1 sig
    exact ⟨mem_erase.mpr ⟨a,mem_univ _⟩,b,c⟩
  · rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,h.rank,hm]
    cases d <;> decide +kernel
  have hr : ∑ i ∈ I, (h.column d i).r = d.gram 0 0 :=
    (sum_congr rfl fun i hi => (show (h.column d i).r = (h.column d i).r*(h.column d i).r
      from by have := (ok i hi).1; nlinarith)).trans (h.pivot_gram d hm 0 0)
  have hs : ∑ i ∈ I, (h.column d i).s = d.gram 1 1 :=
    (sum_congr rfl fun i hi => (show (h.column d i).s = (h.column d i).s*(h.column d i).s
      from by have := (ok i hi).1; nlinarith)).trans (h.pivot_gram d hm 1 1)
  rw [budget,hr,hs]
  simp only [column, sq, h.pivot_gram d hm]
  cases d <;> rfl

/-- Equality of histograms suffices to identify a numbering. -/
theorem identify {α β γ : Type*} [Fintype α] [Fintype β] (x : α → γ) (y : β → γ)
    (same : ∀ f : γ → ℕ, ∑ i, f (x i) = ∑ i, f (y i)) :
    ∃ e : α ≃ β, ∀ i, y (e i) = x i := by
  let g (j : γ) : {i // x i = j} ≃ {i // y i = j} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa using same (fun v => if v = j then 1 else 0))
  exact ⟨(Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv y)),
    fun i => (g (x i) ⟨i,rfl⟩).property⟩

end CatLib.MoritaClassification.HeckeCenter
