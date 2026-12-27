/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.CombLattice

/-! # Path reconstruction from interior lattice points
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open Finset
variable {g j r : ℕ}

/-- Two colours and a third one within a product of level `k`. -/
lemma fusionCoeff_eq_one_iff {k a b c : ℕ} :
    fusionCoeff k a b c = 1 ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0 := by
  simp only [fusionCoeff, Nat.even_iff, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]
  tauto

/-- A colouring of a row and a path, read from the handle, as a point of the lattice. -/
def combPoint (a : Fin g → ℕ) (p : ℕ → ℕ) : CombIndex g → ℤ
  | .inl i => a i
  | .inr u => ((p ((u : ℕ) + 2) : ℤ) -
      if ((u : ℕ) + 2) % 2 = 1 then (a ⟨((u : ℕ) + 2) / 2, by omega⟩ : ℤ) else 0) / 2

/-- The fibre of a colouring of a row and a path. -/
def combFibre (j : ℕ) (a₀ p₁ : ℕ) : Fin (j + 1) :=
  ⟨min j ((p₁ + j - a₀) / 2), by omega⟩

/-- A path to `0` has the colour of the last petal before its end. -/
lemma path_last {k : ℕ} {a : Fin g → ℕ} {p : ℕ → ℕ} (hlast : p (2 * g) = 0)
    (hstep : ∀ (t : ℕ) (ht : t < 2 * g),
      fusionCoeff k (p (t + 1)) (a ⟨t / 2, by omega⟩) (p t) = 1) (hg : 2 ≤ g) :
    p (2 * g - 1) = a ⟨g - 1, by omega⟩ := by
  have h := fusionCoeff_eq_one_iff.1 (hstep (2 * g - 1) (by omega))
  simp only [show 2 * g - 1 + 1 = 2 * g by omega, hlast,
    show (2 * g - 1) / 2 = g - 1 by omega] at h
  omega

section Paths

variable {k c : ℕ} {a : Fin g → ℕ} {p : ℕ → ℕ} (h0 : p 0 = c) (hlast : p (2 * g) = 0)
  (hstep : ∀ (t : ℕ) (ht : t < 2 * g),
    fusionCoeff k (p (t + 1)) (a ⟨t / 2, by omega⟩) (p t) = 1)
  (hc : Even c) (hcj : c ≤ j) (hj : Even j) (hg : 2 ≤ g)
include h0 hlast hstep hc

omit hlast in
lemma parity_path : ∀ t, t ≤ 2 * g →
    (p t + if h : t % 2 = 1 ∧ t / 2 < g then a ⟨t / 2, h.2⟩ else 0) % 2 = 0
  | 0, _ => by simp [h0, Nat.even_iff.1 hc]
  | t + 1, ht => by
    have ih := parity_path t (by omega)
    have h := (fusionCoeff_eq_one_iff.1 (hstep t (by omega))).2.2.2.2
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · rw [dite_eq_right (by omega)] at ih
      rw [dite_eq_left (by omega)]
      simp only [show (t + 1) / 2 = t / 2 by omega]
      omega
    · rw [dite_eq_left (by omega)] at ih
      rw [dite_eq_right (by omega)]
      omega

include hcj hj hg in
/-- The point of a colouring gives back its path. -/
lemma pathColour_combPoint {t : ℕ} (h1 : 1 ≤ t) (ht : t < 2 * g) :
    pathColour j (combPoint a p) (combFibre j (a ⟨0, by omega⟩) (p 1)) t = (p t : ℤ) := by
  have hpar := parity_path h0 hstep hc t (by omega)
  have hjp := Nat.even_iff.1 hj
  rcases (show t = 1 ∨ (2 ≤ t ∧ t < 2 * g - 1) ∨ t = 2 * g - 1 by omega) with rfl | h | rfl
  · have h := fusionCoeff_eq_one_iff.1 (hstep 0 (by omega))
    simp only [h0, Nat.zero_add, Nat.zero_div] at h
    rw [pathColour_one (show 0 < g by omega)]
    simp only [combPoint, combFibre]
    have := Nat.even_iff.1 hc
    omega
  · rw [pathColour_of_mid _ _ h.1 h.2]
    simp only [combPoint, show t - 2 + 2 = t by omega]
    rcases Nat.mod_two_eq_zero_or_one t with hp | hp
    · rw [dite_eq_right (by omega)] at hpar
      simp only [hp, Nat.zero_ne_one, ite_false]
      omega
    · rw [dite_eq_left (by omega)] at hpar
      simp only [hp, ite_true]
      omega
  · have e := path_last hlast hstep hg
    rw [pathColour_last hg, e]
    rfl

include hcj hj hg in
/-- The margins at the point of a colouring are not very negative. -/
lemma combSlack_combPoint_ge (hk : k + 2 = r) (ha : ∀ i, a i ≤ k) (x : CombBound g j) :
    -(4 * (j : ℤ)) ≤ combSlack j r (combPoint a p) x := by
  rcases x with ⟨i, b⟩ | ⟨⟨t, ht⟩, l, q⟩
  · have := ha i
    cases b <;> simp [combSlack, combPoint] <;> omega
  · have h := fusionCoeff_eq_one_iff.1 (hstep (t + 1) (by omega))
    have e1 := abs_le.1 (abs_pathColour_sub_fibre (combPoint a p) l
      (combFibre j (a ⟨0, by omega⟩) (p 1)) (t + 1))
    have e2 := abs_le.1 (abs_pathColour_sub_fibre (combPoint a p) l
      (combFibre j (a ⟨0, by omega⟩) (p 1)) (t + 2))
    rw [pathColour_combPoint h0 hlast hstep hc hcj hj hg (by omega) (by omega)] at e1 e2
    have hb : combPoint a p (.inl ⟨(t + 1) / 2, by omega⟩) = a ⟨(t + 1) / 2, by omega⟩ := rfl
    simp only [show t + 1 + 1 = t + 2 by omega] at h
    fin_cases q <;> simp [combSlack, hb] <;> omega

omit hlast in
include hcj hj hg in
/-- The point and the fibre lie in bounds. -/
lemma combPoint_mem (hk : k + 2 = r) (ha : ∀ i, a i ≤ k) :
    combPoint a p ∈ combBox g r ∧
      ((combFibre j (a ⟨0, by omega⟩) (p 1) : ℕ) * 2 ≤ j + c ∧
        j ≤ (combFibre j (a ⟨0, by omega⟩) (p 1) : ℕ) * 2 + c) := by
  refine ⟨mem_combBox.2 fun u => ?_, ?_⟩
  · rcases u with i | u
    · have := ha i
      simp only [combPoint]
      rw [abs_le]
      omega
    · have h := fusionCoeff_eq_one_iff.1 (hstep ((u : ℕ) + 2) (by omega))
      have := ha ⟨((u : ℕ) + 2) / 2, by omega⟩
      simp only [combPoint]
      rw [abs_le]
      split_ifs <;> omega
  · have h := fusionCoeff_eq_one_iff.1 (hstep 0 (by omega))
    simp only [h0, Nat.zero_add, Nat.zero_div] at h
    have := Nat.even_iff.1 hc
    have := Nat.even_iff.1 hj
    simp only [combFibre]
    omega

end Paths

/-- The colours of a colouring read from the handle. -/
def readPetals {k : ℕ} (a : Fin g → Fin (k + 1)) : Fin g → ℕ := fun i => a i.rev

/-- A path read from the handle. -/
def readPath {k : ℕ} (p : Fin (2 * g + 1) → Fin (k + 1)) (t : ℕ) : ℕ := p ⟨2 * g - t, by omega⟩

/-- All colourings of a row of petals with their paths to `c`. -/
def rowColourings (g k c : ℕ) :
    Finset ((_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))) :=
  univ.sigma fun a => colourPaths k (fun t : Fin (2 * g) => (a ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) c

lemma card_rowColourings {k c : ℕ} (hc : c ≤ k) :
    (rowColourings g k c).card =
      ∑ a : Fin g → Fin (k + 1), petalMultiplicity k (fun i => (a i : ℕ)) c := by
  rw [rowColourings, card_sigma]
  exact sum_congr rfl fun a _ =>
    (petalMultiplicity_eq_card_colourPaths (fun i => (a i : ℕ)) hc).symm

lemma readPath_step {k c : ℕ} {x : (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))}
    (hx : x ∈ rowColourings g k c) :
    readPath x.2 0 = c ∧ readPath x.2 (2 * g) = 0 ∧ ∀ (t : ℕ) (ht : t < 2 * g),
      fusionCoeff k (readPath x.2 (t + 1)) (readPetals x.1 ⟨t / 2, by omega⟩) (readPath x.2 t)
        = 1 := by
  simp only [rowColourings, mem_sigma, mem_univ, true_and, colourPaths, mem_filter] at hx
  refine ⟨hx.2.1, ?_, fun t ht => ?_⟩
  · rw [readPath, show (⟨2 * g - 2 * g, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext (by simp)]
    exact hx.1
  · have h := hx.2.2 ⟨2 * g - (t + 1), by omega⟩
    have e0 : (⟨2 * g - (t + 1), by omega⟩ : Fin (2 * g)).succ =
        (⟨2 * g - t, by omega⟩ : Fin (2 * g + 1)) := Fin.ext (by simp; omega)
    have e1 : (⟨(2 * g - (t + 1)) / 2, by omega⟩ : Fin g) =
        (⟨t / 2, by omega⟩ : Fin g).rev := Fin.ext (by simp; omega)
    rw [e0] at h
    simp only [e1] at h
    exact h

end CatLib.SlTwo.Comb
