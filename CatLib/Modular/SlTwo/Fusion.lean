/-
Adapted from PaperLib at e40841e3, under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Modular.SlTwo.SMatrix

/-! # Truncated Clebsch–Gordan rule on the level alcove -/

@[expose] public section
namespace CatLib.SlTwo

/-- Truncated Clebsch–Gordan coefficient, extended by zero outside the level alcove. -/
def fusionCoeff (level a b c : ℕ) : ℕ :=
  if a + b + c ≤ 2 * level ∧ Even (a + b + c) ∧
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then 1 else 0

/-- Restrict the truncated Clebsch–Gordan rule to the level alcove. -/
abbrev fusion (k : ℕ) (a b c : Weight k) := fusionCoeff k a b c

/-- Every output with nonzero multiplicity belongs to the alcove. -/
theorem output_le {k a b c : ℕ} (h : fusionCoeff k a b c ≠ 0) : c ≤ k := by
  unfold fusionCoeff at h
  split at h <;> omega

/-- Even labels are closed under every fusion channel. -/
theorem even_output {k a b c : ℕ} (ha : Even a) (hb : Even b)
    (h : fusionCoeff k a b c ≠ 0) : Even c := by
  rw [Nat.even_iff] at *
  unfold fusionCoeff at h
  split at h <;> rename_i H
  · rw [Nat.even_iff] at H
    omega
  · contradiction

lemma fusion_comm (k : ℕ) (a b c : Weight k) :
    fusion k a b c = fusion k b a c := by
  simp only [fusion, fusionCoeff]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, ⟨r, hr⟩, h3, h4, h5⟩ <;>
    exact ⟨by omega, ⟨r, by omega⟩, by omega, by omega, by omega⟩

@[simp]
lemma fusion_zero_left (k : ℕ) (a b : Weight k) :
    fusion k 0 a b = if a = b then 1 else 0 := by
  simp only [fusion, fusionCoeff, Fin.val_zero, zero_add]
  congr 1
  apply propext
  constructor
  · rintro ⟨_, _, _, h4, h5⟩
    exact Fin.ext (by omega)
  · rintro rfl
    have ha : a.1 ≤ k := Nat.lt_succ_iff.mp a.2
    exact ⟨by omega, ⟨a.1, by omega⟩, by omega, by omega, by omega⟩

@[simp]
lemma fusion_zero_right (k : ℕ) (a b : Weight k) :
    fusion k a 0 b = if a = b then 1 else 0 := by
  rw [fusion_comm, fusion_zero_left]

@[simp]
lemma fusion_zero_out (k : ℕ) (a b : Weight k) :
    fusion k a b 0 = if b = a then 1 else 0 := by
  simp only [fusion, fusionCoeff, Fin.val_zero, add_zero]
  congr 1
  apply propext
  constructor
  · rintro ⟨_, _, h3, h4, _⟩
    exact Fin.ext (by omega)
  · rintro rfl
    have hb : b.1 ≤ k := Nat.lt_succ_iff.mp b.2
    exact ⟨by omega, ⟨b.1, by omega⟩, by omega, by omega, by omega⟩

lemma fusion_one_right {k : ℕ} (hk : 1 ≤ k) (a c : Weight k) :
    fusion k a ⟨1, by omega⟩ c = if c.1 + 1 = a.1 ∨ a.1 + 1 = c.1 then 1 else 0 := by
  simp only [fusion, fusionCoeff]
  congr 1
  apply propext
  have ha : a.1 ≤ k := Nat.lt_succ_iff.mp a.2
  have hc : c.1 ≤ k := Nat.lt_succ_iff.mp c.2
  constructor
  · rintro ⟨_, ⟨r, hr⟩, h3, h4, h5⟩
    omega
  · rintro (h | h)
    · exact ⟨by omega, ⟨a.1, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨by omega, ⟨c.1, by omega⟩, by omega, by omega, by omega⟩

lemma fusion_eq_one_iff (k : ℕ) (i j m : Weight k) :
    fusion k i j m = 1 ↔
      i.1 + j.1 + m.1 ≤ 2 * k ∧ Even (i.1 + j.1 + m.1) ∧
        i.1 ≤ j.1 + m.1 ∧ j.1 ≤ i.1 + m.1 ∧ m.1 ≤ i.1 + j.1 := by
  simp only [fusion, fusionCoeff, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]

lemma fusion_eq_ite (k : ℕ) (i j m : Weight k) :
    fusion k i j m = if fusion k i j m = 1 then 1 else 0 := by
  simp only [fusion, fusionCoeff]
  split_ifs <;> simp_all

lemma sum_fusion_eq_range {α : Type*} [AddCommMonoid α]
    (k : ℕ) (i j : Weight k) (f : ℕ → α) :
    ∑ m : Weight k, (if fusion k i j m = 1 then f m.1 else 0) =
      ∑ t ∈ Finset.range (min (min i.1 j.1) (k - max i.1 j.1) + 1),
        f (max i.1 j.1 - min i.1 j.1 + 2 * t) := by
  classical
  let L := max i.1 j.1 - min i.1 j.1
  let d := min (min i.1 j.1) (k - max i.1 j.1)
  have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ ↦ (m.1 - L) / 2) (fun m hm ↦ ?_)
    (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun t ht ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_filter] at hm
    rw [fusion_eq_one_iff] at hm
    rcases hm.2 with ⟨h1, ⟨r, hr⟩, h3, h4, h5⟩
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_filter] at hm₁ hm₂
    rw [fusion_eq_one_iff] at hm₁ hm₂
    rcases hm₁.2 with ⟨_, ⟨r₁, hr₁⟩, h3₁, h4₁, _⟩
    rcases hm₂.2 with ⟨_, ⟨r₂, hr₂⟩, h3₂, h4₂, _⟩
    exact Fin.ext (by omega)
  · rw [Finset.mem_range] at ht
    have hlt : L + 2 * t < k + 1 := by omega
    refine ⟨⟨L + 2 * t, hlt⟩, ?_, by dsimp only; omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (fusion_eq_one_iff k i j ⟨L + 2 * t, hlt⟩).mpr ?_⟩
    dsimp only
    exact ⟨by omega, ⟨max i.1 j.1 + t, by omega⟩, by omega, by omega, by omega⟩
  · rw [Finset.mem_filter] at hm
    rw [fusion_eq_one_iff] at hm
    rcases hm.2 with ⟨_, ⟨r, hr⟩, h3, h4, _⟩
    congr 1
    omega

end CatLib.SlTwo
