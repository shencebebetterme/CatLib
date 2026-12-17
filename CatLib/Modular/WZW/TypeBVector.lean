/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:53:12 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBVectorZero
public import CatLib.Modular.WZW.ProbeRotation

/-! # The odd orthogonal vector representation

The signed letters together with a single zero letter parametrize the
weight basis. This gives the character at every evaluation point without
assuming the Weyl character formula or tensor closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "J" => Bool × Fin n
local notation "A" => vector hn hk
local notation "X" => Weight.alcoveModule (A)

theorem vector_degree_injective : Function.Injective (X).p.degree := by
  intro i j e
  rcases vector_support hn hk j with h|⟨u,h⟩
  · exact (vector_zero_index hn hk).unique (e.trans h) h
  exact (vector_step_index hn hk u).unique (e.trans h) h

theorem vector_degree_iff (x : Fin n → ℤ) :
    x ∈ Set.range (X).p.degree ↔ x = 0 ∨ ∃ j : J, x = step j := by
  constructor
  · rintro ⟨i,rfl⟩
    exact vector_support hn hk i
  rintro (rfl|⟨j,rfl⟩)
  · exact (vector_zero_index hn hk).exists
  exact (vector_step_index hn hk j).exists

def vectorLetter : Option (J) → Fin n → ℤ
  | none => 0
  | some j => step j

theorem vectorLetter_injective : Function.Injective (vectorLetter (n := n)) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact (step_ne_zero j he.symm).elim
  · exact (step_ne_zero i he).elim
  exact congrArg some (step_injective he)

theorem letter_mem (j : Option (J)) :
    vectorLetter j ∈ Set.range (X).p.degree := by
  rw [vector_degree_iff]
  cases j with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j,rfl⟩

def vectorEquiv : Option (J) ≃ (X).Index :=
  Equiv.ofBijective (fun j => (letter_mem hn hk j).choose) (by
    constructor
    · intro i j e
      exact vectorLetter_injective ((letter_mem hn hk i).choose_spec.symm.trans
        ((congrArg (X).p.degree e).trans (letter_mem hn hk j).choose_spec))
    · intro i
      rcases vector_support hn hk i with h|⟨j,h⟩
      · exact ⟨none,vector_degree_injective hn hk
          ((letter_mem hn hk none).choose_spec.trans h.symm)⟩
      exact ⟨some j,vector_degree_injective hn hk
        ((letter_mem hn hk (some j)).choose_spec.trans h.symm)⟩)

theorem degree_vectorEquiv (j : Option (J)) :
    (X).p.degree (vectorEquiv hn hk j) = vectorLetter j :=
  (letter_mem hn hk j).choose_spec

theorem vector_probe (b : Fin n → ℕ) :
    (T).probeValue k (A).integrableModule b = 1 + ∑ j, y hn k b j := by
  let : Fintype (A).integrableModule.obj.Index := (A).alcoveFintype
  let : Fintype (X).Index := (A).alcoveFintype
  rw [(T).probeValue_eq]
  change ∑ i, (T).probePhase k b ((T).dynkinCoordinates.symm ((X).p.degree i)) = _
  trans ∑ j : Option (J), (T).probePhase k b ((T).dynkinCoordinates.symm (vectorLetter j))
  · symm
    refine Fintype.sum_equiv (vectorEquiv hn hk) _ _ (fun j => ?_)
    rw [degree_vectorEquiv hn hk j]
  have e := (T).lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  rw [Fintype.sum_option, vectorLetter, e]
  have hz : (T).probePhase k b 0 = 1 := map_one (weightExponential (T).levelForm.form
    ((T).shiftedLevel k) ((T).shiftWeight b))
  rw [hz, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine congrArg (1 + ·) (sum_congr rfl fun j _ => congrArg (letter hn k b j + ·) ?_)
  change (T).probePhase k b ((T).dynkinCoordinates.symm (-eps j)) = _
  have h : (T).dynkinCoordinates.symm (-eps j) = -(T).dynkinCoordinates.symm (eps j) :=
    eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
  rw [h]
  exact map_inv (weightExponential (T).levelForm.form ((T).shiftedLevel k)
    ((T).shiftWeight b)) (Multiplicative.ofAdd ((T).dynkinCoordinates.symm (eps j)))

end CatLib.WZW.TypeB
