/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:41:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Induction

/-! # Ordering E₆ rows with the two minuscule steps

Sixteen times ordinary height, with a small correction in coordinates
zero and two, makes the preferred step strictly larger than every other
admissible upward step. For each row and sign there are at most two
targets that have no earlier parent.
-/

@[expose] public section
namespace CatLib.WZW.TypeE6
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {k l : ℕ}

def baseSize (a : Weight .E₆ k) : ℕ :=
  130*a.val 0 + 176*a.val 1 + 243*a.val 2 + 336*a.val 3 + 240*a.val 4 + 128*a.val 5

/-- The absolute difference of the end coordinates orients the horizontal
exchange of the two end nodes towards the more balanced parent. -/
def size (a : Weight .E₆ k) : ℕ :=
  baseSize a + 2 * ((a.val 0 : ℤ) - a.val 5).natAbs

def stepSize (s : Bool) (i : Fin 27) : ℤ :=
  let z := step (s,i)
  130*z 0 + 176*z 1 + 243*z 2 + 336*z 3 + 240*z 4 + 128*z 5

def stepLevel (s : Bool) (i : Fin 27) : ℤ :=
  let z := step (s,i)
  z 0 + 2*z 1 + 2*z 2 + 3*z 3 + 2*z 4 + z 5

theorem step_level (s : Bool) (i : Fin 27) : E₆.signedLevel (step (s,i)) = stepLevel s i := by
  simp only [signedLevel,rank,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert s i
  decide +kernel

theorem baseSize_eq_add (a : Weight .E₆ k) (x : Weight .E₆ l) (s : Bool) (i : Fin 27)
    (h : x.degree = a.degree + step (s,i)) :
    (baseSize x : ℤ) = baseSize a + stepSize s i := by
  have e (j : Fin 6) : (x.val j : ℤ) = (a.val j : ℤ) + step (s,i) j := congrFun h j
  unfold baseSize stepSize
  push_cast
  rw [e,e,e,e,e,e]
  ring

def lastIndex (a : Weight .E₆ k) (s : Bool) : Fin 27 :=
  if s then
    if a.val 0 = 1 ∧ a.val 5 = 0 then 1
    else if a.val 5 = 1 ∧ a.val 0 = 0 ∧ a.val 2 = 0 ∧ a.val 4 = 0 ∧ a.val 3 = 0 then 5
    else 0
  else
    if a.val 5 = 1 ∧ a.val 0 = 0 ∧ a.val 2 = 0 then 25
    else if a.val 4 = 1 ∧ a.val 0 = 0 ∧ a.val 5 = 0 ∧ a.val 2 = 0 then 24
    else 26

def newIndices (a : Weight .E₆ k) (s : Bool) : Finset (Fin 27) := {topIndex s,lastIndex a s}

theorem mem_newIndices (a : Weight .E₆ k) (s : Bool) (i : Fin 27) :
    i ∈ newIndices a s ↔ i = topIndex s ∨ i = lastIndex a s := by simp [newIndices]

theorem preferred_mem (a : Weight .E₆ k) (x : Weight .E₆ l)
    (h : x.degree = a.degree + step (preferred x)) :
    (preferred x).2 ∈ newIndices a (preferred x).1 := by
  have e (i : Fin 6) : (x.val i : ℤ) = (a.val i : ℤ) + step (preferred x) i := congrFun h i
  have e₀ := e 0
  have e₂ := e 2
  have e₃ := e 3
  have e₄ := e 4
  have e₅ := e 5
  rw [mem_newIndices]
  unfold preferred at e₀ e₂ e₃ e₄ e₅ ⊢
  split_ifs at e₀ e₂ e₃ e₄ e₅ ⊢ <;>
    norm_num [topIndex,lastIndex,step,eps] at e₀ e₂ e₃ e₄ e₅ ⊢ <;>
    split_ifs <;> omega

private theorem available : ∀ s i, stepLevel s i = 1 →
    ((s,i) ≠ (true,0) → stepSize s i < stepSize true 0) ∧
    (step (s,i) 0 ≤ 0 → (s,i) ≠ (false,26) → stepSize s i < stepSize false 26) ∧
    (step (s,i) 0 ≤ 0 → step (s,i) 5 ≤ 0 → (s,i) ≠ (true,1) →
      stepSize s i < stepSize true 1) ∧
    (step (s,i) 0 ≤ 0 → step (s,i) 5 ≤ 0 → step (s,i) 2 ≤ 0 → (s,i) ≠ (false,25) →
      stepSize s i < stepSize false 25) ∧
    (step (s,i) 0 ≤ 0 → step (s,i) 5 ≤ 0 → step (s,i) 2 ≤ 0 → step (s,i) 4 ≤ 0 →
      (s,i) ≠ (false,24) → stepSize s i < stepSize false 24) ∧
    (step (s,i) 0 ≤ 0 → step (s,i) 5 ≤ 0 → step (s,i) 2 ≤ 0 → step (s,i) 4 ≤ 0 →
      step (s,i) 3 ≤ 0 → (s,i) ≠ (true,5) → stepSize s i < stepSize true 5) := by
  decide +kernel

theorem preferred_strict (a : Weight .E₆ k) (x : Weight .E₆ l) (s : Bool) (i : Fin 27)
    (h : x.degree = a.degree + step (s,i)) (hp : stepLevel s i = 1)
    (hn : i ∉ newIndices a s) : stepSize s i < stepSize (preferred x).1 (preferred x).2 := by
  have hi : (s,i) ≠ preferred x := by
    intro e
    have g := preferred_mem a x (h.trans (by rw [e]))
    rw [← e] at g
    exact hn g
  have hz (j : Fin 6) (hj : x.val j = 0) : step (s,i) j ≤ 0 := by
    have e : (x.val j : ℤ) = (a.val j : ℤ) + step (s,i) j := congrFun h j
    omega
  obtain ⟨h0,h5,h2,h4,h3,h1⟩ := available s i hp
  unfold preferred at hi ⊢
  split_ifs at hi ⊢
  · exact h0 hi
  · exact h5 (hz 0 (by omega)) hi
  · exact h2 (hz 0 (by omega)) (hz 5 (by omega)) hi
  · exact h4 (hz 0 (by omega)) (hz 5 (by omega)) (hz 2 (by omega)) hi
  · exact h3 (hz 0 (by omega)) (hz 5 (by omega)) (hz 2 (by omega)) (hz 4 (by omega)) hi
  · exact h1 (hz 0 (by omega)) (hz 5 (by omega)) (hz 2 (by omega)) (hz 4 (by omega))
      (hz 3 (by omega)) hi

private theorem margins : ∀ s i, stepLevel s i = 1 →
    (-1 ≤ step (s,i) 0 - step (s,i) 5 ∧ step (s,i) 0 - step (s,i) 5 ≤ 1) ∧
    ∀ u j, stepLevel u j = 1 → i ≠ topIndex s → stepSize s i < stepSize u j →
      stepSize s i + 4 < stepSize u j ∨
      (j ≠ topIndex u ∧ (step (s,i) 0 - step (s,i) 5).natAbs =
        (step (u,j) 0 - step (u,j) 5).natAbs) := by decide +kernel

private theorem nearer {r : ℕ} (a : Weight .E₆ k) (b : Weight .E₆ r) (x : Weight .E₆ l)
    (s u : Bool) (i j : Fin 27)
    (h : x.degree = a.degree + step (s,i)) (g : x.degree = b.degree + step (u,j))
    (hp : stepLevel s i = 1) (hq : stepLevel u j = 1)
    (hn : i ≠ topIndex s) (he : (u,j) = preferred x)
    (lt : stepSize s i < stepSize u j) : size b < size a := by
  have ha := baseSize_eq_add a x s i h
  have hb := baseSize_eq_add b x u j g
  have h₀ : (x.val 0 : ℤ) = (a.val 0 : ℤ) + step (s,i) 0 := congrFun h 0
  have h₅ : (x.val 5 : ℤ) = (a.val 5 : ℤ) + step (s,i) 5 := congrFun h 5
  have g₀ : (x.val 0 : ℤ) = (b.val 0 : ℤ) + step (u,j) 0 := congrFun g 0
  have g₅ : (x.val 5 : ℤ) = (b.val 5 : ℤ) + step (u,j) 5 := congrFun g 5
  unfold size
  obtain ⟨h₁,h₂⟩ := margins s i hp
  have h₃ := (margins u j hq).1
  rcases h₂ u j hq hn lt with hm|⟨hj,hm⟩
  · omega
  have hx : x.val 0 = 0 ∧ x.val 5 = 0 := by
    unfold preferred at he
    split_ifs at he <;> simp_all only [Prod.mk.injEq,topIndex] <;> grind
  omega

theorem earlier_parent (a : Weight .E₆ k) (x : Weight .E₆ (k+1)) (s : Bool) (i : Fin 27)
    (h : x.degree = a.degree + step (s,i)) (hp : stepLevel s i = 1)
    (hn : i ∉ newIndices a s) :
    ∃ b : Weight .E₆ k, E₆.level b.val = E₆.level a.val ∧ size b < size a ∧
      x.degree = b.degree + step (preferred x) := by
  have hl := level_eq_add a x (s,i) h
  rw [step_level,hp] at hl
  obtain ⟨c,hc,hm⟩ := label_step x (by omega)
  have he : E₆.level c.val = E₆.level a.val := by omega
  refine ⟨⟨c.val,he.le.trans a.property⟩,he,?_,hc⟩
  change size c < size a
  have hq : stepLevel (preferred x).1 (preferred x).2 = 1 := by
    rw [← step_level,Prod.mk.eta,preferred_level]
  exact nearer a c x s _ i _ h hc hp hq (fun e => hn ((mem_newIndices _ _ _).mpr
    (Or.inl e))) rfl (preferred_strict a x s i h hp hn)

end CatLib.WZW.TypeE6
