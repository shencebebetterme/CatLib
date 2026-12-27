/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.PetalPaths
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Coordinates and boundary inequalities for paired fusion paths
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open Finset

/-- The coordinates of the lattice of combs. -/
abbrev CombIndex (g : ℕ) : Type := Fin g ⊕ Fin (2 * g - 3)

variable {g : ℕ}

/-- The colours of the petals at a point of the lattice. -/
def petalColours (σ : CombIndex g → ℤ) : Fin g → ℕ := fun i => (σ (.inl i)).toNat

/-- The colour before bundle `t` in the comb of colour `j` at a point of the lattice. -/
def pathColour (j : ℕ) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) (t : ℕ) : ℤ :=
  if h₀ : t = 0 then j else if h₁ : t = 1 then
    (if h : 0 < g then σ (.inl ⟨0, h⟩) + 2 * l - j else 0)
  else if h : t < 2 * g - 1 then
    (if t % 2 = 1 then σ (.inl ⟨t / 2, by omega⟩) else 0) + 2 * σ (.inr ⟨t - 2, by omega⟩)
  else if h : t = 2 * g - 1 ∧ 0 < g then σ (.inl ⟨g - 1, by omega⟩) else 0

/-- The point is `w` inside the colours below `r`. -/
def IsInterior (j r w : ℕ) (σ : CombIndex g → ℤ) : Prop :=
  (∀ i, (w + j : ℤ) ≤ σ (.inl i) ∧ 2 * σ (.inl i) + w + 2 * j + 4 ≤ 2 * (r : ℤ)) ∧
  ∀ (t : ℕ) (l : Fin (j + 1)), 1 ≤ t → ∀ ht : t + 1 < 2 * g,
    let p := pathColour j σ l t; let p' := pathColour j σ l (t + 1)
    let b := σ (.inl ⟨t / 2, by omega⟩)
    p + w ≤ p' + b ∧ p' + w ≤ p + b ∧ b + w ≤ p + p' ∧ p + p' + b + w + 4 ≤ 2 * (r : ℤ)

lemma card_combIndex (hg : 2 ≤ g) : Fintype.card (CombIndex g) = 3 * g - 3 := by
  simp
  omega

/-- The points of size at most `r`. -/
def combBox (g r : ℕ) : Finset (CombIndex g → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(r : ℤ)) r

open Classical in
/-- The points `w` inside the colours below `r`, as a finite set. -/
def combPoints (g j r w : ℕ) : Finset (CombIndex g → ℤ) :=
  (combBox g r).filter fun σ => IsInterior j r w σ

lemma mem_combBox {r : ℕ} {σ : CombIndex g → ℤ} : σ ∈ combBox g r ↔ ∀ u, |σ u| ≤ (r : ℤ) := by
  simp [combBox, Fintype.mem_piFinset, abs_le]

/-- An interval of integers has at most that many points. -/
lemma card_Icc_neg_le (n : ℕ) : (Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

/-- A slab in a box has at most one layer for each value of a function that is injective in one
coordinate. -/
lemma card_le_slab {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) → ℤ) (i : ι)
    (hf : ∀ σ τ : ι → ℤ, (∀ u, u ≠ i → σ u = τ u) → f σ = f τ → σ i = τ i) (r K : ℕ)
    (S : Finset (ι → ℤ)) (hbox : ∀ σ ∈ S, ∀ u, |σ u| ≤ (r : ℤ)) (hS : ∀ σ ∈ S, |f σ| ≤ (K : ℤ)) :
    S.card ≤ (2 * K + 1) * (2 * r + 1) ^ (Fintype.card ι - 1) := by
  let T : Finset (ι → ℤ) :=
    Fintype.piFinset fun u => if u = i then Icc (-(K : ℤ)) K else Icc (-(r : ℤ)) r
  have hmap : ∀ σ ∈ S, Function.update σ i (f σ) ∈ T := fun σ hσ => by
    refine Fintype.mem_piFinset.2 fun u => ?_
    rcases eq_or_ne u i with rfl | hu
    · simpa [abs_le] using hS σ hσ
    · simpa [hu, abs_le] using hbox σ hσ u
  have hinj : Set.InjOn (fun σ : ι → ℤ => Function.update σ i (f σ)) S := fun σ _ τ _ h => by
    have hne : ∀ u, u ≠ i → σ u = τ u := fun u hu => by simpa [hu] using congrFun h u
    have hfi : f σ = f τ := by simpa using congrFun h i
    funext u
    rcases eq_or_ne u i with rfl | hu
    exacts [hf σ τ hne hfi, hne u hu]
  refine (card_le_card_of_injOn _ hmap hinj).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl, card_Icc_neg_le]
  congr 1
  rw [prod_congr rfl fun u hu => ?_, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  rw [ite_eq_right (mem_erase.1 hu).1, card_Icc_neg_le]

variable {j r : ℕ}

/-- The colours of a path in the middle, as affine forms. -/
lemma pathColour_of_mid (σ : CombIndex g → ℤ) (l : Fin (j + 1)) {t : ℕ} (h2 : 2 ≤ t)
    (h : t < 2 * g - 1) :
    pathColour j σ l t = (if t % 2 = 1 then σ (.inl ⟨t / 2, by omega⟩) else 0) +
      2 * σ (.inr ⟨t - 2, by omega⟩) := by
  rw [pathColour, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h]

lemma pathColour_one (hg : 0 < g) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) :
    pathColour j σ l 1 = σ (.inl ⟨0, hg⟩) + 2 * l - j := by
  rw [pathColour, dite_eq_right (by omega), dite_eq_left rfl, dite_eq_left hg]

lemma pathColour_last (hg : 2 ≤ g) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) :
    pathColour j σ l (2 * g - 1) = σ (.inl ⟨g - 1, by omega⟩) := by
  rw [pathColour, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

/-- Only the first colour of a path sees the fibre. -/
lemma abs_pathColour_sub_fibre (σ : CombIndex g → ℤ) (l l' : Fin (j + 1)) (t : ℕ) :
    |pathColour j σ l t - pathColour j σ l' t| ≤ 2 * (j : ℤ) := by
  have := l.isLt
  have := l'.isLt
  simp only [pathColour]
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

/-- The colours of a path move by at most three times the distance of the points. -/
lemma abs_pathColour_sub {σ τ : CombIndex g → ℤ} {M : ℕ} (h : ∀ u, |τ u - σ u| ≤ (M : ℤ))
    (l : Fin (j + 1)) (t : ℕ) : |pathColour j τ l t - pathColour j σ l t| ≤ 3 * (M : ℤ) := by
  simp only [abs_le] at h
  simp only [pathColour]
  split_ifs with h₀ h₁ hg ht ho hlast <;> rw [abs_le] <;> constructor
  all_goals first
    | omega
    | linarith [h (.inl ⟨0, hg⟩)]
    | linarith [h (.inl ⟨t / 2, by omega⟩), h (.inr ⟨t - 2, by omega⟩)]
    | linarith [h (.inl ⟨g - 1, by omega⟩)]

/-- The points of the interior have size at most `r`. -/
lemma abs_le_of_isInterior (hg : 2 ≤ g) {w : ℕ} {σ : CombIndex g → ℤ} (h : IsInterior j r w σ)
    (u : CombIndex g) : |σ u| ≤ (r : ℤ) := by
  rcases u with i | u
  · have := h.1 i
    rw [abs_le]
    omega
  · have ha := h.1 ⟨((u : ℕ) + 2) / 2, by omega⟩
    have hp := h.2 ((u : ℕ) + 2) ⟨0, by omega⟩ (by omega) (by omega)
    dsimp only at hp
    rw [pathColour_of_mid σ _ (by omega) (by omega)] at hp
    simp only [Nat.add_sub_cancel, Fin.eta] at hp
    rw [abs_le]
    split_ifs at hp <;> omega

/-- The indices of the inequalities of a comb. -/
abbrev CombBound (g j : ℕ) : Type := (Fin g × Bool) ⊕ (Fin (2 * g - 2) × Fin (j + 1) × Fin 4)

/-- The margins in the inequalities of a comb. -/
def combSlack (j r : ℕ) (σ : CombIndex g → ℤ) : CombBound g j → ℤ
  | .inl (i, false) => σ (.inl i)
  | .inl (i, true) => r - 2 - σ (.inl i)
  | .inr (t, l, q) =>
    let p := pathColour j σ l ((t : ℕ) + 1); let p' := pathColour j σ l ((t : ℕ) + 2)
    let b := σ (.inl ⟨((t : ℕ) + 1) / 2, by omega⟩)
    ![p' + b - p, p + b - p', p + p' - b, 2 * r - 4 - p - p' - b] q

lemma isInterior_of_combSlack {σ : CombIndex g → ℤ} {w : ℕ}
    (h : ∀ x, (w + 2 * j : ℤ) ≤ combSlack j r σ x) : IsInterior j r w σ := by
  refine ⟨fun i => ?_, fun t l ht htg => ?_⟩
  · have h0 := h (.inl (i, false))
    have h1 := h (.inl (i, true))
    simp only [combSlack] at h0 h1
    constructor <;> omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h' := fun q => h (.inr (⟨s, by omega⟩, l, q))
    have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
    simp [combSlack] at h0 h1 h2 h3
    simp only [add_assoc, Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The margins move by at most seven times the distance of the points. -/
lemma abs_combSlack_sub {σ τ : CombIndex g → ℤ} {M : ℕ} (h : ∀ u, |τ u - σ u| ≤ (M : ℤ))
    (x : CombBound g j) : |combSlack j r τ x - combSlack j r σ x| ≤ 7 * (M : ℤ) := by
  rcases x with ⟨i, b⟩ | ⟨t, l, q⟩
  · have := abs_le.1 (h (.inl i))
    cases b <;> simp only [combSlack] <;> rw [abs_le] <;> constructor <;> omega
  · have hb := abs_le.1 (h (.inl ⟨((t : ℕ) + 1) / 2, by omega⟩))
    have hp := abs_le.1 (abs_pathColour_sub h l ((t : ℕ) + 1))
    have hp' := abs_le.1 (abs_pathColour_sub h l ((t : ℕ) + 2))
    fin_cases q <;> simp [combSlack] <;> rw [abs_le] <;> constructor <;> omega

/-- Every margin is injective in one coordinate. -/
lemma exists_combSlack_injective (hg : 2 ≤ g) (x : CombBound g j) :
    ∃ u : CombIndex g, ∀ σ τ : CombIndex g → ℤ, (∀ v, v ≠ u → σ v = τ v) →
      combSlack j r σ x = combSlack j r τ x → σ u = τ u := by
  rcases x with ⟨i, b⟩ | ⟨t, l, q⟩
  · refine ⟨.inl i, fun σ τ _ h => ?_⟩
    cases b <;> simp only [combSlack] at h <;> omega
  · -- the coordinate of the colour between the two bundles of one petal
    obtain ⟨t, ht⟩ := t
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · refine ⟨.inr ⟨t, by omega⟩, fun σ τ hne h => ?_⟩
      have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => hne _ (by simp)
      have e : pathColour j σ l (t + 1) = pathColour j τ l (t + 1) := by
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · simp only [Nat.zero_add, pathColour_one (show 0 < g by omega), hl]
        · rw [pathColour_of_mid σ l (by omega) (by omega),
            pathColour_of_mid τ l (by omega) (by omega), hl,
            hne (.inr ⟨t + 1 - 2, by omega⟩) (by simp [Fin.ext_iff]; omega)]
      have e' : ∀ ρ : CombIndex g → ℤ,
          pathColour j ρ l (t + 2) = 2 * ρ (.inr ⟨t, by omega⟩) := fun ρ => by
        rw [pathColour_of_mid ρ l (by omega) (by omega), ite_eq_right (by omega)]
        simp
      fin_cases q <;> simp [combSlack, e, e', hl] at h <;> omega
    · refine ⟨.inr ⟨t - 1, by omega⟩, fun σ τ hne h => ?_⟩
      have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => hne _ (by simp)
      have e : ∀ ρ : CombIndex g → ℤ,
          pathColour j ρ l (t + 1) = 2 * ρ (.inr ⟨t - 1, by omega⟩) := fun ρ => by
        rw [pathColour_of_mid ρ l (by omega) (by omega), ite_eq_right (by omega)]
        simp only [zero_add, show t + 1 - 2 = t - 1 by omega]
      have e' : pathColour j σ l (t + 2) = pathColour j τ l (t + 2) := by
        rcases (show t + 2 < 2 * g - 1 ∨ t + 2 = 2 * g - 1 by omega) with h2 | h2
        · rw [pathColour_of_mid σ l (by omega) h2, pathColour_of_mid τ l (by omega) h2, hl,
            hne (.inr ⟨t + 2 - 2, by omega⟩) (by simp [Fin.ext_iff]; omega)]
        · rw [h2, pathColour_last hg, pathColour_last hg, hl]
      fin_cases q <;> simp [combSlack, e, e', hl] at h <;> omega

end CatLib.SlTwo.Comb
