/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:15 +08:00
-/
module

public import CatLib.Modular.WZW.TypeALetter
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Exterior weights in type A

The Dynkin coordinates of an exterior weight are consecutive differences
of its subset indicator. A simple reflection swaps two adjacent bits.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "J" => Fin (n+1)

/-- The empty and full exterior powers both give the vacuum. -/
def exteriorLabel (r : ℕ) (i : Fin n) : ℕ := if i.val+1 = r then 1 else 0

theorem exterior_level (r : ℕ) : (T).level (exteriorLabel r) ≤ 1 := by
  by_cases h : ∃ i : Fin n, i.val + 1 = r
  · obtain ⟨i,rfl⟩ := h
    have e : (exteriorLabel (i.val+1) : Fin n → ℕ) = Pi.single i 1 := by
      ext j
      simp [exteriorLabel, Pi.single_apply, Fin.ext_iff]
    rw [e]
    simp [level, Pi.single_apply, comark]
  · push Not at h
    simp [level, exteriorLabel, h]

def exterior (r : ℕ) : Weight (T) k :=
  ⟨exteriorLabel r,(exterior_level hn r).trans hk⟩

theorem exterior_minuscule (r : ℕ) : (exterior hn hk r).IsMinuscule :=
  ((exterior hn hk r).minuscule_iff_of_simply_laced rfl).mpr (exterior_level hn r)

def initial (n r : ℕ) : Finset (Fin (n+1)) := univ.filter (fun j => j.val < r)

theorem card_initial {r : ℕ} (hr : r ≤ n+1) : (initial n r).card = r := by
  rw [initial, Fin.card_filter_val_lt, min_eq_right hr]

def subsetDegree (s : Finset J) : Fin n → ℤ := ∑ j ∈ s, eps j

theorem subsetDegree_apply (s : Finset J) (i : Fin n) :
    subsetDegree s i = (if i.castSucc ∈ s then 1 else 0) - (if i.succ ∈ s then 1 else 0) := by
  simp [subsetDegree, Finset.sum_apply, eps, sum_sub_distrib]

theorem initial_degree (r : ℕ) : subsetDegree (initial n r) = (exterior hn hk r).degree := by
  ext i
  rw [subsetDegree_apply]
  change _ = ((exteriorLabel r i : ℕ) : ℤ)
  simp only [initial, mem_filter, mem_univ, true_and, Fin.val_castSucc, Fin.val_succ, exteriorLabel]
  split_ifs <;> omega

theorem subsetDegree_inj {s u : Finset J} (hc : s.card = u.card)
    (e : subsetDegree s = subsetDegree u) : s = u := by
  let f (j : J) : ℤ := (if j ∈ s then 1 else 0) - (if j ∈ u then 1 else 0)
  have he (j : J) : f j = f 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := congrFun e i
      rw [subsetDegree_apply, subsetDegree_apply] at h
      rw [← ih]
      unfold f
      omega
  have hz : f 0 = 0 := by
    have h : ∑ j, f j = 0 := by simp [f, sum_sub_distrib, hc]
    simp_rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  ext j
  have eq := (he j).trans hz
  unfold f at eq
  split_ifs at eq <;> simp_all only [one_ne_zero, sub_zero, zero_sub, neg_eq_zero]

theorem dominant_initial (s : Finset J) (h : ∀ i, 0 ≤ subsetDegree s i) :
    s = initial n s.card := by
  have down (j : J) (hj : j ∈ s) : ∀ l : J, l ≤ j → l ∈ s := by
    induction j using Fin.induction with
    | zero =>
      intro l hl
      rwa [le_antisymm hl (Fin.zero_le l)]
    | succ i ih =>
      have hi := h i
      rw [subsetDegree_apply, ite_eq_left hj] at hi
      have hc : i.castSucc ∈ s := by split at hi <;> simp_all
      intro l hl
      by_cases e : l = i.succ
      · rwa [e]
      exact ih hc l (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hl e))
  apply eq_of_subset_of_card_le _ (card_initial (card_le_univ s |>.trans_eq (Fintype.card_fin _))).le
  intro j hj
  have hsub : initial n (j.val+1) ⊆ s := by
    intro l hl
    simp only [initial, mem_filter] at hl
    exact down j hj l (by omega)
  have hle := card_le_card hsub
  rw [card_initial (by omega)] at hle
  exact mem_filter.mpr ⟨mem_univ _,hle⟩

open QuantumGroup.Lusztig WeightModule

theorem reflect_letter (i : Fin n) (j : J) :
    reflectedDegree ((T).quantumDatum k) i (eps j) =
      eps (Equiv.swap i.castSucc i.succ j) := by
  have ne := i.castSucc_lt_succ.ne
  change eps j - eps j i • (T).cartan i = _
  by_cases e : j = i.castSucc
  · subst j
    rw [Equiv.swap_apply_left, show eps i.castSucc i = 1 by simp [eps, ne],
      one_smul, ← eps_step hn i, add_sub_cancel_right]
  by_cases g : j = i.succ
  · subst j
    rw [Equiv.swap_apply_right, show eps i.succ i = -1 by simp [eps, ne.symm],
      neg_one_smul, sub_neg_eq_add, eps_step]
  rw [Equiv.swap_apply_of_ne_of_ne e g, show eps j i = 0 by simp [eps,e,g], zero_smul, sub_zero]

theorem reflect_subset (i : Fin n) (s : Finset J) :
    reflectedDegree ((T).quantumDatum k) i (subsetDegree s) =
      subsetDegree (s.map (Equiv.swap i.castSucc i.succ).toEmbedding) := by
  rw [subsetDegree, subsetDegree, sum_map]
  change _ = ∑ j ∈ s, eps (Equiv.swap i.castSucc i.succ j)
  simp_rw [← reflect_letter (k := k) hn]
  ext j
  simp only [reflectedDegree, Finset.sum_apply, sum_sub_distrib, sum_mul]

end CatLib.WZW.TypeA
