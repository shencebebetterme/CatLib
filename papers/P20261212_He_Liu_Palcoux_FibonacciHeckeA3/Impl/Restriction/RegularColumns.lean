/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RegularAction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Obstructions

/-! # The regular dimension profile of the rank-twenty-four dual

The central restriction calculation and the regular fusion matrices
give the complete spectrum from the vacuum vector `(0,0)`. In the last
exclusion we use a trace bound on two Fibonacci matchings. This avoids
any assumption about the generated fusion subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction FourPivot Finset
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (hm : h.m = candidate 0 0)
local notation "u₀" => fusionUnitClass (C := C) ℂ

private theorem tally_count {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    tally L (· == x) = L.count x := by
  unfold tally
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    simp [add_comm]

section
variable [Fintype (SimpleClass C)]
local notation "I" => Finset.univ.erase u₀

include hm in
private theorem admissible :
    ∀ f : Column → ℕ, (hecke.map f).sum = ∑ i ∈ I, f (h.column .regular i) := by
  obtain ⟨L, mem, hist⟩ := h.spectrum .regular hm
  have total (f : Weight → ℕ) : ((labels L).map f).sum = ∑ i, f (h.wt i) := by
    rw [labels,List.map_cons,List.sum_cons,List.map_map, hist (f ∘ (·.dim .regular)),
      ← add_sum_erase _ _ (mem_univ u₀)]
    rw [show h.wt u₀ = (1,0) by simp [wt]]
    exact congrArg (f (1,0) + ·) (sum_congr rfl fun i hi => by
      rw [wt, ite_eq_right (mem_erase.mp hi).1]; rfl)
  have tally' (P : Weight → Bool) :
      tally (labels L) P = ∑ i, if P (h.wt i) then 1 else 0 := total _
  have num :
      tally (labels L) (· == (0,1)) = #{i | h.wt i = (0,1)} := by simp [tally']
  rcases alternatives L mem with good | ⟨has,rest⟩ | ⟨pos,unbal⟩ | ⟨many,n,excess⟩
  · exact good ▸ hist
  · exfalso
    have pos := List.count_pos_iff.mpr has
    rw [← tally_count,tally'] at pos
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #{i | h.wt i = (0,2)} by simpa using pos)
    have dx : fusionFPDim ℂ x.rep = 2 * φ := by
      rw [h.wt_dim hm,(mem_filter.mp hx).2]
      simp
    apply no_twice_golden_of_profile ℂ x _ dx
    intro i hi
    have v : h.column .regular i ∈ L := by
      rw [← List.count_pos_iff,← tally_count,tally,hist]
      simpa using (card_pos.mpr (show {k ∈ I | h.column .regular k = h.column .regular i}.Nonempty
        from ⟨i, mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,rfl⟩⟩))
    have p := rest _ v
    simp only [exceptionalSet,List.mem_cons,List.not_mem_nil,or_false] at p
    dsimp only
    rw [h.column_dimension .regular hm i hi]
    rcases p with z|z|z|z|z <;> rw [z] <;> norm_num
  · rw [num] at pos
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have a := (mem_filter.mp hi).2
    rw [tally',tally'] at unbal
    exact (unbal (sign_count h.wt (h.fib hm i a) (h.matchingPartner hm i a))).elim
  · rw [num] at many
    have special_count :
        tally L (· == special) = #{i ∈ I | h.column .regular i = special} := by
      rw [tally,hist]
      simp
    rw [special_count] at many
    obtain ⟨i,j,a,b,_,tr⟩ := h.small_pair hm many
    rw [tally',tally'] at excess
    exact (not_lt_of_ge excess (small_trace h.wt (h.fib hm i a) (h.fib hm j b)
      (h.matchingPartner hm i a) (h.matchingPartner hm j b) tr n)).elim

include hm in
/-- At most one self-dual label has dimension `φ²`. -/
theorem unique_square {i j : SimpleClass C}
    (di : fusionFPDim ℂ i.rep = φ^2) (dj : fusionFPDim ℂ j.rep = φ^2)
    (si : fusionDualClass ℂ i = i) (sj : fusionDualClass ℂ j = j) : i = j := by
  let P := {k ∈ I | h.column .regular k = special}
  have num : #P = 1 := by
    have n : tally hecke (· == special) = 1 := by decide +kernel
    rw [tally,h.admissible hm] at n
    simpa [P] using n
  have mem (x : SimpleClass C) (d : fusionFPDim ℂ x.rep = φ^2)
      (s : fusionDualClass ℂ x = x) : x ∈ P := by
    have ne : x ≠ u₀ := by
      intro z
      rw [z,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Real.goldenRatio_sq] at d
      linarith [Real.goldenRatio_pos]
    have q : ((h.wt x).1 : ℝ) + (h.wt x).2 * φ = ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * φ := by
      rw [← h.wt_dim hm,d,Real.goldenRatio_sq]
      norm_num
      ring
    have v := GoldenRatio.coeff_nat q
    rw [wt,ite_eq_right ne,Column.dim] at v
    have u : (h.column .regular x).sign .regular ≠ 0 :=
      fun hz => (h.column_dual .regular hm x ne hz).2.1 s
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
    generalize h.column .regular x = c at v u ⊢
    cases c
    simp only [Column.sign,special,Column.mk.injEq] at v u ⊢
    omega
  exact card_le_one.mp num.le i (mem i di si) j (mem j dj sj)

end

private def tab (i : Fin 24) : Weight := (Row.r24.a i,Row.r24.b i)

private theorem form (f : Weight → ℕ) :
    ∑ i, f (tab i) = ((labels hecke).map f).sum := by
  have q : List.Perm (List.ofFn tab) (labels hecke) := by decide +kernel
  have e := (q.map f).sum_eq
  rw [List.map_ofFn,List.sum_ofFn] at e
  exact e

include hm in
/-- The spectrum `(1,3,5,6,5,3,1)` at the successive powers of `φ`, with
the tensor unit at index zero. This is the dimension step of Theorem 3.1. -/
theorem regular_dims :
    ∃ e : Fin 24 ≃ SimpleClass C, e 0 = u₀ ∧ Row.r24.Realizes e := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨e,he⟩ := identify tab h.wt (fun f => by
    rw [form,labels,List.map_cons,List.sum_cons,List.map_map,
      h.admissible hm (f ∘ (·.dim .regular)),← add_sum_erase _ _ (mem_univ u₀)]
    rw [show h.wt u₀ = (1,0) by simp [wt]]
    exact congrArg (f (1,0) + ·) (sum_congr rfl fun i hi => by
      rw [wt, ite_eq_right (mem_erase.mp hi).1]; rfl))
  refine ⟨e, ?_, ?_⟩
  · by_contra ne
    have q := h.wt_gap hm _ ne
    rw [h.wt_dim hm,he, show tab 0 = (1,0) from rfl] at q
    exact Real.one_lt_goldenRatio.not_ge (by simpa using q)
  change ∀ i : Fin 24, fusionFPDim ℂ (e i).rep = Row.r24.dim i
  intro i
  rw [h.wt_dim hm, he i]
  rfl

end CatLib.MoritaClassification.HeckeCenter
