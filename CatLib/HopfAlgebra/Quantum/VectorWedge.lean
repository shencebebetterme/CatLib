/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:03:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeWedge
public import CatLib.HopfAlgebra.Quantum.WeightChain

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

theorem labels : WeightModule.ChainLabels o.label π i (o.letters D π i a) := ⟨h.label⟩

theorem letters_injective : Function.Injective (o.letters D π i a) :=
  h.labels.letters_injective

theorem degree :
    (∑ p, o.label (o.letters D π i a p)) = fun j => ((Pi.single (π i) 1 : Fin n → ℕ) j : ℤ) :=
  h.labels.degree

theorem pos_count (j : Fin n) :
    (∑ p, if o.label (o.letters D π i a p) (π j) = source .pos then 1 else 0) =
      if j < i then 1 else 0 :=
  h.labels.pos_count j

theorem neg_count (j : Fin n) :
    (∑ p, if o.label (o.letters D π i a p) (π j) = source .neg then 1 else 0) =
      if j ≤ i then 1 else 0 :=
  h.labels.neg_count j

variable [Fintype Ω] [DecidableEq Ω]

theorem chain : (o.letterModule D).LetterChain π i (o.letters D π i a) where
  label := h.label
  short := o.shortLetters D _
  param := h.param
  lower j hj := by
    let p : Fin i.val := ⟨j.val,hj⟩
    change (o.representation D).ρ _ (o.basis D (o.letters D π i a p.castSucc)) =
      o.basis D (o.letters D π i a p.succ)
    rw [dp_one_basis, h.label, source, letters_succ]
    simp [p]
  raise j hj := by
    let p : Fin i.val := ⟨j.val,hj⟩
    change (o.representation D).ρ _ (o.basis D (o.letters D π i a p.succ)) =
      o.basis D (o.letters D π i a p.castSucc)
    rw [dp_one_basis, h.label, source, letters_succ]
    simp [p, o.reflect_twice D]

variable [CharZero k]

theorem inner (j : Fin n) (hj : j < i) (s : Half) :
    (o.tensorPower D (i.val+1)).obj.ρ (dp D s (π j) 1) (o.wedge D (o.letters D π i a)) = 0 := by
  exact h.chain.inner j hj s

/-- The alternating tensor satisfies every graded highest-vector relation. -/
theorem highest :
    GradedHighest (Pi.single (π i) 1) (o.tensorPower D (i.val+1)) (o.wedge D (o.letters D π i a)) := by
  exact h.chain.highest

theorem realizable : Realizable D (Pi.single (π i) 1) := ⟨_,_,h.highest⟩

end VectorChain
end CatLib.QuantumGroup.MinusculeOrbit
