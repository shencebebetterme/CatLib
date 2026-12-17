/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:55:25 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Induction

/-! # Preferred predecessors for the E₈ adjoint action

Each new positive shift is characterized by its source coordinates.
For a non-preferred level-raising step the same target occurs from
an earlier source via one of the first eight positive roots.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
variable {k l : ℕ}

def newIndices (a : Weight .E₈ k) : Finset (Fin 120) :=
  Finset.univ.filter fun i =>
    i = 0 ∨
      (i = 1 ∧ a.val 7 = 1) ∨
      (i = 2 ∧ a.val 7 = 0 ∧ a.val 6 = 1) ∨
      (i = 3 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 1) ∨
      (i = 4 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 1) ∨
      (i = 5 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 1) ∨
      (i = 6 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 1 = 1) ∨
      (i = 7 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 1) ∨
      (i = 9 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 0 ∧ a.val 0 = 1) ∨
      (i = 23 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 0 ∧ a.val 1 = 0 ∧ a.val 7 = 1)

theorem mem_newIndices (a : Weight .E₈ k) (i : Fin 120) :
    i ∈ newIndices a ↔ i = 0 ∨
      (i = 1 ∧ a.val 7 = 1) ∨
      (i = 2 ∧ a.val 7 = 0 ∧ a.val 6 = 1) ∨
      (i = 3 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 1) ∨
      (i = 4 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 1) ∨
      (i = 5 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 1) ∨
      (i = 6 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 1 = 1) ∨
      (i = 7 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 1) ∨
      (i = 9 ∧ a.val 7 = 0 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 0 ∧ a.val 0 = 1) ∨
      (i = 23 ∧ a.val 6 = 0 ∧ a.val 5 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 ∧ a.val 2 = 0 ∧ a.val 1 = 0 ∧ a.val 7 = 1) := by
  simp only [newIndices,Finset.mem_filter,Finset.mem_univ,true_and]

theorem zero_mem_newIndices (a : Weight .E₈ k) : 0 ∈ newIndices a :=
  (mem_newIndices a 0).mpr (Or.inl rfl)

theorem newIndices_bound (a : Weight .E₈ k) (i : Fin 120) (h : i ∈ newIndices a) :
    i.val ≤ 7 ∨ i = 9 ∨ i = 23 := by
  rw [mem_newIndices] at h
  omega

theorem preferred_mem (a : Weight .E₈ k) (x : Weight .E₈ l)
    (h : x.degree = a.degree + eps (preferred x)) : preferred x ∈ newIndices a := by
  have e (i : Fin 8) : (x.val i : ℤ) = (a.val i : ℤ) + eps (preferred x) i := congrFun h i
  have h_0 := e 0
  have h_1 := e 1
  have h_2 := e 2
  have h_3 := e 3
  have h_4 := e 4
  have h_5 := e 5
  have h_6 := e 6
  have h_7 := e 7
  rw [mem_newIndices]
  unfold preferred at h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 ⊢
  split_ifs at h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 ⊢ <;>
    norm_num [eps_0,eps_1,eps_2,eps_3,eps_4,eps_5,eps_6,eps_7,eps_9,eps_23] at h_0 h_1 h_2 h_3 h_4 h_5 h_6 h_7 ⊢ <;> omega

private theorem available : ∀ i : Fin 120, 0 < stepLevel i →
    (i ≠ 0 → stepSize i < stepSize 0) ∧
    (eps i 7 ≤ 0 → i ≠ 1 → stepSize i < stepSize 1) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → i ≠ 2 → stepSize i < stepSize 2) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → i ≠ 3 → stepSize i < stepSize 3) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → i ≠ 4 → stepSize i < stepSize 4) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → i ≠ 5 → stepSize i < stepSize 5) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 1 ≤ 0 → i ≠ 6 → stepSize i < stepSize 6) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → i ≠ 7 → stepSize i < stepSize 7) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → eps i 0 ≤ 0 → i ≠ 9 → False) ∧
    (eps i 7 ≤ 0 → eps i 6 ≤ 0 → eps i 5 ≤ 0 → eps i 4 ≤ 0 → eps i 3 ≤ 0 → eps i 2 ≤ 0 → eps i 1 ≤ 0 → i ≠ 23 → False) := by
  decide +kernel

theorem preferred_strict (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) (hp : E₈.level a.val < E₈.level x.val)
    (hn : i ∉ newIndices a) :
    (preferred x).val ≤ 7 ∧ stepSize i < stepSize (preferred x) := by
  have hi : i ≠ preferred x := by
    rintro rfl
    exact hn (preferred_mem a x h)
  have hr : 0 < stepLevel i := by
    rw [level_eq_add a x i h] at hp
    omega
  have hz (j : Fin 8) (hj : x.val j = 0) : eps i j ≤ 0 := by
    have e : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
    omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h9,h23⟩ := available i hr
  unfold preferred at hi ⊢
  split_ifs at hi ⊢
  · exact ⟨by decide,h0 hi⟩
  · exact ⟨by decide,h1 (hz 7 (by omega)) hi⟩
  · exact ⟨by decide,h2 (hz 7 (by omega)) (hz 6 (by omega)) hi⟩
  · exact ⟨by decide,h3 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) hi⟩
  · exact ⟨by decide,h4 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) hi⟩
  · exact ⟨by decide,h5 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) hi⟩
  · exact ⟨by decide,h6 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 1 (by omega)) hi⟩
  · exact ⟨by decide,h7 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) hi⟩
  · exact (h9 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) (hz 0 (by omega)) hi).elim
  · exact (h23 (hz 7 (by omega)) (hz 6 (by omega)) (hz 5 (by omega)) (hz 4 (by omega)) (hz 3 (by omega)) (hz 2 (by omega)) (hz 1 (by omega)) hi).elim

theorem early_level : ∀ i : Fin 120, i.val ≤ 7 ∨ i = 9 → 0 < stepLevel i := by
  decide +kernel

theorem earlier_parent (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) (hp : E₈.level a.val < E₈.level x.val)
    (hi : i ∉ newIndices a) :
    ∃ (b : Weight .E₈ k) (j : Fin 120), E₈.level b.val ≤ E₈.level a.val ∧ size b < size a ∧
      x.degree = b.degree + eps j ∧ j ∈ newIndices b ∧ j.val ≤ 7 := by
  obtain ⟨hle,hlt⟩ := preferred_strict a x i h hp hi
  have hx : 0 < E₈.level x.val := by omega
  have he := preferred_level x hx
  have sl := early_level (preferred x) (Or.inl hle)
  have ha := level_eq_add a x i h
  have hn : i ≠ 0 := fun e => hi (e.symm ▸ zero_mem_newIndices a)
  have hn' := (stepLevel_upper i).not.mpr hn
  have h₂ := stepLevel_le i
  have eq : E₈.level (predecessor x (preferred x)) ≤ E₈.level a.val := by omega
  let b : Weight .E₈ k := ⟨predecessor x (preferred x),eq.trans a.property⟩
  have hb : x.degree = b.degree + eps (preferred x) := preferred_degree x hx
  refine ⟨b,preferred x,eq,?_,hb,preferred_mem b x hb,hle⟩
  have sa := size_eq_add a x i h
  have sb := size_eq_add b x _ hb
  omega

end CatLib.WZW.TypeE8
