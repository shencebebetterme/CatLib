module

public import CatLib.HopfAlgebra.Quantum.MinusculeWedge

/-! # Fundamental highest vectors along a chain of simple roots

After renumbering by a permutation, suppose the first fundamental weight is minuscule and the first `i`
Cartan rows are those of the vector chain with a common parameter.
A quantum alternating tensor of the first `i + 1` vector weights
then realizes the fundamental weight at node `i` (zero-based).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig
set_option backward.isDefEq.respectTransparency false
variable {k Ω : Type} [Field k] {n : ℕ}
  (D : Datum k (Fin n)) (o : MinusculeOrbit D.A Ω) (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Ω)

/-- The initial rows agree with the type A chain and have local parameter `q`. -/
structure VectorChain : Prop where
  top : ∀ j, o.label a (π j) = if j.val = 0 then 1 else 0
  cartan : ∀ l : Fin n, l < i → ∀ j, D.A (π j) (π l) =
    if j = l then 2 else if l.val + 1 = j.val ∨ j.val + 1 = l.val then -1 else 0
  param : ∀ l, l < i → D.param (π l) = D.q

/-- Orbit letters obtained by moving the vector weight down the chain. -/
def letters : Fin (i.val + 1) → Ω :=
  Fin.induction (motive := fun _ => Ω) a (fun p b => o.reflect (π ⟨p.val,by omega⟩) b)

variable {D o π i a} (h : o.VectorChain D π i a)

namespace VectorChain

theorem letters_succ (j : Fin i.val) :
    o.letters D π i a j.succ =
      o.reflect (π ⟨j.val,by omega⟩) (o.letters D π i a j.castSucc) := by
  simp [letters]

include h

theorem label (p : Fin (i.val+1)) (j : Fin n) :
    o.label (o.letters D π i a p) (π j) =
      (if p.val = j.val then 1 else 0) - (if p.val = j.val+1 then 1 else 0) := by
  induction p using Fin.induction generalizing j with
  | zero =>
    simp [letters, h.top, eq_comm]
  | succ p ih =>
    let l : Fin n := ⟨p.val,by omega⟩
    have e : o.label (o.letters D π i a p.castSucc) (π l) = 1 := by
      rw [ih]; simp [l]
    rw [letters_succ, o.coord, e, one_mul, h.cartan l p.isLt, ih]
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff, l]
    split_ifs <;> omega

theorem letters_injective : Function.Injective (o.letters D π i a) := by
  intro p r he
  let j : Fin n := ⟨p.val,by omega⟩
  have hpr := congrArg (fun x => o.label x (π j)) he
  rw [h.label, h.label] at hpr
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
    (∑ p, o.label (o.letters D π i a p)) = fun j => ((Pi.single (π i) 1 : Fin n → ℕ) j : ℤ) := by
  funext j
  obtain ⟨j,rfl⟩ := π.surjective j
  simp only [Finset.sum_apply, h.label, Finset.sum_sub_distrib, sum_indicator, Pi.single_apply,
    π.injective.eq_iff]
  split_ifs <;> omega

theorem pos_count (j : Fin n) :
    (∑ p, if o.label (o.letters D π i a p) (π j) = source .pos then 1 else 0) =
      if j < i then 1 else 0 := by
  have e (p : Fin (i.val + 1)) :
      (if o.label (o.letters D π i a p) (π j) = source .pos then 1 else 0) =
        if p.val = j.val + 1 then 1 else 0 := by
    rw [h.label, source]
    split_ifs <;> omega
  simp only [e, sum_indicator]
  split_ifs <;> omega

theorem neg_count (j : Fin n) :
    (∑ p, if o.label (o.letters D π i a p) (π j) = source .neg then 1 else 0) =
      if j ≤ i then 1 else 0 := by
  have e (p : Fin (i.val + 1)) :
      (if o.label (o.letters D π i a p) (π j) = source .neg then 1 else 0) =
        if p.val = j.val then 1 else 0 := by
    rw [h.label, source]
    split_ifs <;> omega
  simp only [e, sum_indicator]
  split_ifs <;> omega

variable [CharZero k] [Fintype Ω] [DecidableEq Ω]

theorem inner (j : Fin n) (hj : j < i) (s : Half) :
    (o.tensorPower D (i.val+1)).obj.ρ (dp D s (π j) 1) (o.wedge D (o.letters D π i a)) = 0 := by
  let p : Fin i.val := ⟨j.val,hj⟩
  apply o.wedge_pair D _ (π j) (h.param j hj) p.castSucc p.succ rfl _ _ _ _ s
  · rw [h.label]
    simp [p]
  · rw [h.label]
    simp [p]
  · exact (letters_succ p).symm
  · intro r hr hs
    rw [h.label]
    simp only [p, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hr hs
    rw [ite_eq_right hr, ite_eq_right hs, sub_zero]

/-- The alternating tensor satisfies every graded highest-vector relation. -/
theorem highest :
    GradedHighest (Pi.single (π i) 1) (o.tensorPower D (i.val+1)) (o.wedge D (o.letters D π i a)) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,o.wedge_ne_zero D _ h.letters_injective,?_⟩
  · rw [← h.degree]
    exact o.wedge_weight D _
  · intro j m hm
    obtain ⟨j,rfl⟩ := π.surjective j
    by_cases h₁ : j < i ∧ m = 1
    · rw [h₁.2]; exact h.inner _ h₁.1 _
    apply o.wedge_killed D
    rw [h.pos_count]
    split <;> omega
  · intro j m hm
    obtain ⟨j,rfl⟩ := π.surjective j
    simp only [Pi.single_apply, π.injective.eq_iff] at hm
    by_cases h₁ : j < i ∧ m = 1
    · rw [h₁.2]; exact h.inner _ h₁.1 _
    apply o.wedge_killed D
    rw [h.neg_count]
    split_ifs at * <;> omega
  · rw [← h.degree]
    exact o.wedge_proj D _

theorem realizable : Realizable D (Pi.single (π i) 1) := ⟨_,_,h.highest⟩

end VectorChain
end CatLib.QuantumGroup.MinusculeOrbit
