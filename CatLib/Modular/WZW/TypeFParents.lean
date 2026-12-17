/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:13:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetterBounds
public import CatLib.Modular.WZW.ProbeIsolation

/-! # Predecessors of short-root steps in the F₄ alcove

Order the weights by level, then by the sum of the simple-root
coordinates. A level-raising step has an earlier predecessor whenever
one can subtract a higher short root. The table of remaining indices
records the cases in which this reduction is unavailable.
-/

@[expose] public section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k l : ℕ}

def size (a : Weight .F₄ k) : ℕ :=
  11*a.val 0 + 21*a.val 1 + 15*a.val 2 + 8*a.val 3

def newIndices (a : Weight .F₄ k) : Finset (Fin 12) :=
  if a.val 3 = 1 then
    if a.val 2 = 0 ∧ a.val 1 = 0 then {0,1,7} else {0,1}
  else if a.val 3 = 0 ∧ a.val 2 = 1 then {0,2} else {0}

theorem zero_mem_newIndices (a : Weight .F₄ k) : 0 ∈ newIndices a := by
  unfold newIndices
  split_ifs <;> simp

theorem one_mem_newIndices (a : Weight .F₄ k) (h : a.val 3 = 1) : 1 ∈ newIndices a := by
  rw [newIndices,ite_eq_left h]
  split <;> simp

theorem two_mem_newIndices (a : Weight .F₄ k) (h₃ : a.val 3 = 0) (h₂ : a.val 2 = 1) :
    2 ∈ newIndices a := by simp [newIndices,h₃,h₂]

def stepSize : Fin 12 → ℕ := ![8,7,6,5,4,4,3,3,2,2,1,1]

theorem stepSize_eq : ∀ i : Fin 12, (stepSize i : ℤ) =
    11*eps i 0 + 21*eps i 1 + 15*eps i 2 + 8*eps i 3 := by decide +kernel

theorem size_eq_add (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) : size x = size a + stepSize i := by
  have e (j : Fin 4) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  apply Nat.cast_injective (R := ℤ)
  unfold size
  push_cast
  rw [stepSize_eq,e,e,e,e]
  ring

theorem size_step (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) : size a < size x := by
  rw [size_eq_add a x i h]
  exact Nat.lt_add_of_pos_right ((show ∀ i, 0 < stepSize i from by decide) i)

theorem level_eq_add (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) :
    (F₄.level x.val : ℤ) = F₄.level a.val + F₄.signedLevel (eps i) := by
  rw [← signedLevel_cast, ← signedLevel_cast, ← map_add]
  exact congrArg F₄.signedLevel h

theorem level_step (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) :
    F₄.level x.val = F₄.level a.val ∨ F₄.level x.val = F₄.level a.val + 1 := by
  have e := level_eq_add a x i h
  have hl : ∀ i, F₄.signedLevel (eps i) = 0 ∨ F₄.signedLevel (eps i) = 1 := by
    intro j
    rw [eps_level]
    revert j
    decide
  have := hl i
  omega

theorem negative_interior (a : Weight .F₄ k) (x : Weight .F₄ (k+1)) (i : Fin 12)
    (h : x.degree = a.degree + -eps i) :
    ∃ c : Weight .F₄ k, x = closedLabel c ∧ F₄.level c.val ≤ F₄.level a.val ∧
      size c < size a ∧ a.degree = c.degree + eps i := by
  have e : a.degree = x.degree + eps i := by rw [h,neg_add_cancel_right]
  have le : F₄.level x.val ≤ F₄.level a.val := by have := level_step x a i e; omega
  exact ⟨⟨x.val, le.trans a.property⟩,rfl,le,size_step x a i e,e⟩

theorem eps_table : ∀ i, eps i =
    ![![0,0,0,1], ![0,0,1,-1], ![0,1,-1,0], ![1,-1,1,0],
      ![-1,0,1,0], ![1,0,-1,1], ![-1,1,-1,1], ![1,0,0,-1],
      ![0,-1,1,1], ![-1,1,0,-1], ![0,0,-1,2], ![0,-1,2,-1]] i := by
  decide +kernel

theorem level_rise (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1) :
    F₄.signedLevel (eps i) = 1 := by
  have := level_eq_add a x i h
  omega

theorem level_horizontal (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val) :
    i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
  have e := level_eq_add a x i h
  have h₀ : F₄.signedLevel (eps i) = 0 := by omega
  rw [eps_level] at h₀
  clear e hp h
  revert i
  decide

private theorem earlier_cases (a : Weight .F₄ k) (x : Weight .F₄ l) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1)
    (hi : i ∉ newIndices a) :
    (0 < x.val 3 ∧ stepSize i < 8) ∨
    (x.val 3 = 0 ∧ 0 < x.val 2 ∧ stepSize i < 7) ∨
    (x.val 3 = 0 ∧ x.val 2 = 0 ∧ 0 < x.val 1 ∧ stepSize i < 6) := by
  have e (j : Fin 4) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  have e₁ := e 1
  have e₂ := e 2
  have e₃ := e 3
  have h₀ : i ≠ 0 := fun e => hi (e.symm ▸ zero_mem_newIndices a)
  have h₁ : i = 1 → a.val 3 ≠ 1 := fun e z => hi (e.symm ▸ one_mem_newIndices a z)
  have h₂ : i = 2 → a.val 3 = 0 → a.val 2 ≠ 1 :=
    fun e z u => hi (e.symm ▸ two_mem_newIndices a z u)
  have h₇ : i = 7 → a.val 3 = 1 → a.val 2 = 0 → a.val 1 ≠ 0 := by
    rintro rfl z y w
    exact hi (by simp [newIndices,z,y,w])
  rw [eps_table] at e₁ e₂ e₃
  rcases (eps_level_one_iff i).mp (level_rise a x i h hp) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [stepSize] at e₁ e₂ e₃ ⊢ <;> omega

theorem earlier_parent (a : Weight .F₄ k) (x : Weight .F₄ (k+1)) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hp : F₄.level x.val = F₄.level a.val + 1)
    (hi : i ∉ newIndices a) :
    ∃ (b : Weight .F₄ k) (j : Fin 12), F₄.level b.val = F₄.level a.val ∧ size b < size a ∧
      x.degree = b.degree + eps j ∧ j ∈ newIndices b ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by
  have hs := size_eq_add a x i h
  have hl := a.property
  have hc := earlier_cases a x i h hp hi
  rw [level_eq,level_eq] at hp
  rw [level_eq] at hl
  rcases hc with ⟨h₃,hi⟩|⟨h₃,h₂,hi⟩|⟨h₃,h₂,h₁,hi⟩
  · let b : Weight .F₄ k := ⟨![x.val 0,x.val 1,x.val 2,x.val 3-1], by
      rw [level_eq]; simp; omega⟩
    have e : x.degree = b.degree + eps 0 := by
      ext j
      change Fin 4 at j
      rw [eps_table]
      fin_cases j <;> simp [Weight.degree,b]; omega
    have hb : size x = size b + 8 := size_eq_add b x 0 e
    exact ⟨b,0,by rw [level_eq,level_eq]; simp [b]; omega,by omega,e,
      zero_mem_newIndices b,Or.inl rfl⟩
  · let b : Weight .F₄ k := ⟨![x.val 0,x.val 1,x.val 2-1,1], by
      rw [level_eq]; simp; omega⟩
    have e : x.degree = b.degree + eps 1 := by
      ext j
      change Fin 4 at j
      rw [eps_table]
      fin_cases j <;> simp [Weight.degree,b] <;> omega
    have hb : size x = size b + 7 := size_eq_add b x 1 e
    exact ⟨b,1,by rw [level_eq,level_eq]; simp [b]; omega,by omega,e,
      one_mem_newIndices b rfl,Or.inr (Or.inl rfl)⟩
  · let b : Weight .F₄ k := ⟨![x.val 0,x.val 1-1,1,0], by
      rw [level_eq]; simp; omega⟩
    have e : x.degree = b.degree + eps 2 := by
      ext j
      change Fin 4 at j
      rw [eps_table]
      fin_cases j <;> simp [Weight.degree,b] <;> omega
    have hb : size x = size b + 6 := size_eq_add b x 2 e
    exact ⟨b,2,by rw [level_eq,level_eq]; simp [b]; omega,by omega,e,
      two_mem_newIndices b rfl rfl,Or.inr (Or.inr rfl)⟩

end CatLib.WZW.TypeF
