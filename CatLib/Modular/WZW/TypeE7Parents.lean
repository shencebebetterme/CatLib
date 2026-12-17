/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:34:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Induction
public import CatLib.Modular.WZW.ProbeIsolation

/-! # The first parent of an E₇ minuscule shift

The preferred predecessor has the smallest secondary grading among
the parents one level lower. In particular, every upward shift outside
the listed set was already reached by a step numbered at most six.
-/

@[expose] public section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
variable {k l : ℕ}

def newIndices (a : Weight .E₇ k) : Finset (Fin 28) :=
  Finset.univ.filter fun i =>
    i = 0 ∨
      (i = 1 ∧ a.val 6 = 1) ∨
      (i = 2 ∧ a.val 6 = 0 ∧ a.val 5 = 1) ∨
      (i = 3 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 1) ∨
      (i = 4 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 1) ∨
      (i = 5 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 1) ∨
      (i = 6 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 1 = 1) ∨
      (i = 11 ∧ a.val 6 = 1 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧
        a.val 2 = 0 ∧ a.val 1 = 0) ∨
      (i = 12 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧
        a.val 2 = 0 ∧ a.val 0 = 1)

theorem mem_newIndices (a : Weight .E₇ k) (i : Fin 28) :
    i ∈ newIndices a ↔ i = 0 ∨
      (i = 1 ∧ a.val 6 = 1) ∨
      (i = 2 ∧ a.val 6 = 0 ∧ a.val 5 = 1) ∨
      (i = 3 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 1) ∨
      (i = 4 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 1) ∨
      (i = 5 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 1) ∨
      (i = 6 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 1 = 1) ∨
      (i = 11 ∧ a.val 6 = 1 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧
        a.val 2 = 0 ∧ a.val 1 = 0) ∨
      (i = 12 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧
        a.val 2 = 0 ∧ a.val 0 = 1) := by
  simp only [newIndices,Finset.mem_filter,Finset.mem_univ,true_and]

theorem zero_mem_newIndices (a : Weight .E₇ k) : 0 ∈ newIndices a :=
  (mem_newIndices a 0).mpr (Or.inl rfl)

theorem newIndices_bound (a : Weight .E₇ k) (i : Fin 28) (h : i ∈ newIndices a) :
    i.val ≤ 6 ∨ i = 11 ∨ i = 12 := by
  rw [mem_newIndices] at h
  omega

theorem negative_interior (a : Weight .E₇ k) (x : Weight .E₇ (k+1)) (i : Fin 28)
    (h : x.degree = a.degree + -eps i) :
    ∃ c : Weight .E₇ k, x = closedLabel c ∧ E₇.level c.val ≤ E₇.level a.val ∧
      size c < size a ∧ a.degree = c.degree + eps i := by
  have e : a.degree = x.degree + eps i := by rw [h,neg_add_cancel_right]
  have le : E₇.level x.val ≤ E₇.level a.val := by have := level_step x a i e; omega
  exact ⟨⟨x.val, le.trans a.property⟩,rfl,le,size_step x a i e,e⟩

theorem preferred_mem (a : Weight .E₇ k) (x : Weight .E₇ l)
    (h : x.degree = a.degree + eps (preferred x)) : preferred x ∈ newIndices a := by
  have e (i : Fin 7) : (x.val i : ℤ) = (a.val i : ℤ) + eps (preferred x) i := congrFun h i
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  have h₄ := e 4
  have h₅ := e 5
  have h₆ := e 6
  rw [mem_newIndices]
  unfold preferred at h₀ h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  split_ifs at h₀ h₁ h₂ h₃ h₄ h₅ h₆ ⊢ <;>
    norm_num [eps] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ ⊢ <;> omega

private theorem available : ∀ i : Fin 28, i.val < 12 →
    (i ≠ 0 → stepSize i < stepSize 0) ∧
    (eps i 6 ≤ 0 → i ≠ 1 → stepSize i < stepSize 1) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → i ≠ 2 → stepSize i < stepSize 2) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → i ≠ 3 → stepSize i < stepSize 3) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → i ≠ 4 → stepSize i < stepSize 4) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → i ≠ 5 → stepSize i < stepSize 5) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 1 ≤ 0 → i ≠ 6 → stepSize i < stepSize 6) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → eps i 1 ≤ 0 → i ≠ 11 → False) ∧
    (eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → eps i 0 ≤ 0 → i ≠ 12 → False) := by
  decide +kernel

theorem preferred_strict (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) (hp : E₇.level x.val = E₇.level a.val + 1)
    (hn : i ∉ newIndices a) :
    (preferred x).val ≤ 6 ∧ stepSize i < stepSize (preferred x) := by
  have hi : i ≠ preferred x := by
    rintro rfl
    exact hn (preferred_mem a x h)
  have hr : i.val < 12 := by
    rw [level_eq_add a x i h] at hp
    split at hp <;> omega
  have hz (j : Fin 7) (hj : x.val j = 0) : eps i j ≤ 0 := by
    have e : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
    omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h11,h12⟩ := available i hr
  unfold preferred at hi ⊢
  split_ifs at hi ⊢
  · exact ⟨by decide,h0 hi⟩
  · exact ⟨by decide,h1 (hz 6 (by omega)) hi⟩
  · exact ⟨by decide,h2 (hz 6 (by omega)) (hz 5 (by omega)) hi⟩
  · exact ⟨by decide,h3 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) hi⟩
  · exact ⟨by decide,h4 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) hi⟩
  · exact ⟨by decide,h5 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) hi⟩
  · exact ⟨by decide,h6 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 1 (by omega)) hi⟩
  · exact (h11 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) (hz 1 (by omega)) hi).elim
  · exact (h12 (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) (hz 0 (by omega)) hi).elim

theorem earlier_parent (a : Weight .E₇ k) (x : Weight .E₇ (k+1)) (i : Fin 28)
    (h : x.degree = a.degree + eps i) (hp : E₇.level x.val = E₇.level a.val + 1)
    (hi : i ∉ newIndices a) :
    ∃ (b : Weight .E₇ k) (j : Fin 28), E₇.level b.val = E₇.level a.val ∧ size b < size a ∧
      x.degree = b.degree + eps j ∧ j ∈ newIndices b ∧ j.val ≤ 6 := by
  obtain ⟨hle,hlt⟩ := preferred_strict a x i h hp hi
  have hx : 0 < E₇.level x.val := by omega
  have he := preferred_level x hx
  rw [ite_eq_left (show (preferred x).val < 12 by omega)] at he
  have eq : E₇.level (predecessor x (preferred x)) = E₇.level a.val := by omega
  let b : Weight .E₇ k := ⟨predecessor x (preferred x),eq.le.trans a.property⟩
  have hb : x.degree = b.degree + eps (preferred x) := preferred_degree x hx
  refine ⟨b,preferred x,eq,?_,hb,preferred_mem b x hb,hle⟩
  have sa := size_eq_add a x i h
  have sb := size_eq_add b x _ hb
  omega

end CatLib.WZW.TypeE7
