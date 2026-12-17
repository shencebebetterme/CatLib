/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:36:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightWedge

/-! # Fundamental weights from a chain of one-step strings

The vector representation of a classical family and part of the E₈
adjoint graph have the same sequence of labels and arrows. A single
alternating-tensor argument applies to either sequence.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open MinusculeOrbit
set_option backward.isDefEq.respectTransparency false
/-- The successive differences of the standard coordinate vectors. -/
structure ChainLabels {Ω : Type} {n : ℕ} (label : Ω → Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (v : Fin (i.val+1) → Ω) : Prop where
  coord : ∀ p j, label (v p) (π j) =
    (if p.val = j.val then 1 else 0) - (if p.val = j.val+1 then 1 else 0)

namespace ChainLabels
variable {Ω : Type} {n : ℕ} {label : Ω → Fin n → ℤ} {π : Equiv.Perm (Fin n)}
  {i : Fin n} {v : Fin (i.val+1) → Ω} (h : ChainLabels label π i v)
include h

theorem letters_injective : Function.Injective v := by
  intro p r he
  let j : Fin n := ⟨p.val,by omega⟩
  have hpr := congrArg (fun x => label x (π j)) he
  rw [h.coord, h.coord] at hpr
  simp only [j] at hpr
  split_ifs at hpr <;> omega

omit h in
private theorem sum_indicator (R : Type*) [AddCommMonoid R] [One R] (m x : ℕ) :
    (∑ p : Fin m, if p.val = x then (1 : R) else 0) = if x < m then 1 else 0 := by
  by_cases hx : x < m
  · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem (⟨x,hx⟩ : Fin m) (Finset.mem_univ _)]
    · simp
    · exact fun p _ hp => ite_eq_right (mt Fin.ext hp)
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right (by omega)

theorem degree :
    (∑ p, label (v p)) = fun j => ((Pi.single (π i) 1 : Fin n → ℕ) j : ℤ) := by
  funext j
  obtain ⟨j,rfl⟩ := π.surjective j
  simp only [Finset.sum_apply, h.coord, Finset.sum_sub_distrib, sum_indicator, Pi.single_apply,
    π.injective.eq_iff]
  split_ifs <;> omega

theorem pos_count (j : Fin n) :
    (∑ p, if label (v p) (π j) = source .pos then 1 else 0) =
      if j < i then 1 else 0 := by
  have e (p : Fin (i.val + 1)) :
      (if label (v p) (π j) = source .pos then 1 else 0) =
        if p.val = j.val + 1 then 1 else 0 := by
    rw [h.coord, source]
    split_ifs <;> omega
  simp only [e, sum_indicator]
  split_ifs <;> omega

theorem neg_count (j : Fin n) :
    (∑ p, if label (v p) (π j) = source .neg then 1 else 0) =
      if j ≤ i then 1 else 0 := by
  have e (p : Fin (i.val + 1)) :
      (if label (v p) (π j) = source .neg then 1 else 0) =
        if p.val = j.val then 1 else 0 := by
    rw [h.coord, source]
    split_ifs <;> omega
  simp only [e, sum_indicator]
  split_ifs <;> omega

end ChainLabels

variable {k : Type} [Field k] {n : ℕ} {D : Datum k (Fin n)}
  (X : WeightModule D) (π : Equiv.Perm (Fin n)) (i : Fin n) (v : Fin (i.val+1) → X.Index)

/-- Initial segment of a vector chain, on selected vectors in any weight module. -/
structure LetterChain : Prop where
  label : ∀ p j, X.p.degree (v p) (π j) =
    (if p.val = j.val then 1 else 0) - (if p.val = j.val+1 then 1 else 0)
  short : ∀ j, X.ShortLetters v j
  param : ∀ j, j < i → D.param (π j) = D.q
  lower : ∀ (j : Fin n) (hj : j < i),
    X.obj.ρ (dp D .neg (π j) 1) (X.p.basis (v (Fin.castSucc (⟨j.val,hj⟩ : Fin i.val)))) =
      X.p.basis (v (Fin.succ (⟨j.val,hj⟩ : Fin i.val)))
  raise : ∀ (j : Fin n) (hj : j < i),
    X.obj.ρ (dp D .pos (π j) 1) (X.p.basis (v (Fin.succ (⟨j.val,hj⟩ : Fin i.val)))) =
      X.p.basis (v (Fin.castSucc (⟨j.val,hj⟩ : Fin i.val)))

variable {X π i v} (h : X.LetterChain π i v)
namespace LetterChain
include h

theorem labels : ChainLabels X.p.degree π i v := ⟨h.label⟩

variable [CharZero k]

theorem inner (j : Fin n) (hj : j < i) (s : Half) :
    (X.tensorPower (i.val+1)).obj.ρ (dp D s (π j) 1) (X.wedge v) = 0 := by
  let p : Fin i.val := ⟨j.val,hj⟩
  refine X.wedge_pair v (π j) (h.param j hj) p.castSucc p.succ rfl ?_ ?_ (h.short _)
    (h.lower j hj) (h.raise j hj) ?_ s
  · rw [h.label]
    simp [p]
  · rw [h.label]
    simp [p]
  · intro r hr hs
    rw [h.label]
    simp only [p, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr hs
    rw [ite_eq_right hr, ite_eq_right hs, sub_zero]

/-- The alternating tensor satisfies every graded highest-vector relation. -/
theorem highest :
    GradedHighest (Pi.single (π i) 1) (X.tensorPower (i.val+1)) (X.wedge v) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,X.wedge_ne_zero v h.labels.letters_injective,?_⟩
  · rw [← h.labels.degree]
    exact X.wedge_weight v
  · intro j m hm
    obtain ⟨j,rfl⟩ := π.surjective j
    by_cases h₁ : j < i ∧ m = 1
    · rw [h₁.2]; exact h.inner _ h₁.1 _
    apply X.wedge_killed _ _ _ (h.short _)
    rw [h.labels.pos_count]
    split <;> omega
  · intro j m hm
    obtain ⟨j,rfl⟩ := π.surjective j
    simp only [Pi.single_apply, π.injective.eq_iff] at hm
    by_cases h₁ : j < i ∧ m = 1
    · rw [h₁.2]; exact h.inner _ h₁.1 _
    apply X.wedge_killed _ _ _ (h.short _)
    rw [h.labels.neg_count]
    split_ifs at * <;> omega
  · rw [← h.labels.degree]
    exact X.wedge_proj v

theorem realizable : Realizable D (Pi.single (π i) 1) := ⟨_,_,h.highest⟩

end LetterChain
end CatLib.QuantumGroup.Lusztig.WeightModule
