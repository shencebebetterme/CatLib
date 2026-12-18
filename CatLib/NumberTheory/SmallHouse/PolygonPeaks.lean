/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:24:51 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Polygon

/-! # Sums of two and three cosine modes at eleven and thirteen -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {u v w : ℂ}

private def pair (p i j k : ℕ) : ℤ := approxTone p (i*k) + approxTone p (j*k)

private theorem two (hp : p = 11 ∨ p = 13) :
    ∀ i j : Fin 7, 0 < i.val → i.val ≤ p/2 → 0 < j.val → j.val ≤ p/2 →
    (∃ k : Fin 6, 135 ≤ pair p i j (k.val+1)) ∧
    (∃ k : Fin 6, pair p i j (k.val+1) ≤ -135) ∧
    (∃ k : Fin 6, 235 ≤ |pair p i j (k.val+1)|) := by
  rcases hp with rfl|rfl <;> decide +kernel

private def triple (i j l k : ℕ) := pair 13 i j k + approxTone 13 (l*k)

private def pattern (i j l a b d : ℕ) : Prop :=
  (i = a ∧ (j = b ∧ l = d ∨ j = d ∧ l = b)) ∨
  (i = b ∧ (j = a ∧ l = d ∨ j = d ∧ l = a)) ∨
  (i = d ∧ (j = a ∧ l = b ∨ j = b ∧ l = a))

private instance (i j l a b d : ℕ) : Decidable (pattern i j l a b d) := by
  unfold pattern
  infer_instance

private theorem three :
    ∀ i j l : Fin 7, 0 < i.val → 0 < j.val → 0 < l.val →
    (∃ k : Fin 6, 237 ≤ |triple i j l (k.val+1)|) ∨
    pattern i j l 1 3 4 ∨ pattern i j l 2 5 6 := by
  decide +kernel


theorem constant_bound (hp : p = 11 ∨ p = 13) (hu : IsPrimitiveRoot u p)
    (hv : IsPrimitiveRoot v p) {d : ℝ}
    (h : ∀ k < p, k ≠ 0 → |tone u 1 k + tone v 1 k + d| ≤ 76/33) :
    d ≠ 0 ∧ |d| < 1 := by
  obtain ⟨i,hi,ti,f⟩ := frequency (by omega) hu
  obtain ⟨j,hj,tj,g⟩ := frequency (by omega) hv
  have near (m : Fin 6) :
      |(pair p i j (m.val+1) : ℝ) + 100*d| < 235 := by
    let k := m.val+1
    have le := h k (by unfold k; omega) (by unfold k; omega)
    rw [f,g] at le
    change |(pair p i j k : ℝ) + 100*d| < 235
    rw [pair,Int.cast_add,abs_lt]
    constructor <;> linarith only [abs_le.mp le,abs_le.mp (estimate hp (i*k)),
      abs_le.mp (estimate hp (j*k))]
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := two hp ⟨i,by omega⟩ ⟨j,by omega⟩ hi ti hj tj
  constructor
  · rintro rfl
    have b : (235:ℝ) ≤ |(pair p i j (t.val+1) : ℝ)| := by exact_mod_cast ht
    exact b.not_gt (by simpa using near t)
  have a : (135:ℝ) ≤ pair p i j (r.val+1) := by exact_mod_cast hr
  have b : (pair p i j (s.val+1) : ℝ) ≤ -135 := by exact_mod_cast hs
  rw [abs_lt]
  constructor <;> linarith only [a,b,abs_lt.mp (near r),abs_lt.mp (near s)]

def periodSum (i j l : ℕ) :=
  tone (vertex 13) 1 i + tone (vertex 13) 1 j + tone (vertex 13) 1 l

private theorem pattern_eq {i j l a b d : ℕ} (h : pattern i j l a b d) :
    periodSum i j l = periodSum a b d := by
  rcases h with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    unfold periodSum <;> ring

theorem periods (hu : IsPrimitiveRoot u 13) (hv : IsPrimitiveRoot v 13) (hw : IsPrimitiveRoot w 13)
    (h : ∀ k < 13, k ≠ 0 → |tone u 1 k + tone v 1 k + tone w 1 k| ≤ 76/33) :
    let y := tone u 1 1 + tone v 1 1 + tone w 1 1
    y = periodSum 1 3 4 ∨ y = periodSum 2 5 6 := by
  obtain ⟨i,hi,ti,f⟩ := frequency (by decide) hu
  obtain ⟨j,hj,tj,g⟩ := frequency (by decide) hv
  obtain ⟨l,hl,tl,r⟩ := frequency (by decide) hw
  dsimp only
  rw [f,g,r,mul_one,mul_one,mul_one]
  rcases three ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨l,by omega⟩ hi hj hl with ⟨m,e⟩|a|b
  · let k := m.val+1
    have le := h k (by unfold k; omega) (by unfold k; omega)
    rw [f,g,r] at le
    have high : (237:ℝ) ≤ |(triple i j l k : ℝ)| := by exact_mod_cast e
    exfalso
    apply high.not_gt
    rw [triple,pair,Int.cast_add,Int.cast_add,abs_lt]
    have c := estimate (p := 13) (.inr rfl)
    constructor <;> linarith only [abs_le.mp le,abs_le.mp (c (i*k)),
      abs_le.mp (c (j*k)),abs_le.mp (c (l*k))]
  · exact .inl (pattern_eq a)
  · exact .inr (pattern_eq b)

end CatLib.CyclotomicMean.Harmonic
