/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:00:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.HopfAlgebra.Quantum.WeightWord

/-! # Weight words in a minuscule orbit

Each letter contributes at most one step in a root direction.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι Ω : Type} [Field k] [CharZero k] [Fintype Ω] [DecidableEq Ω]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω)

def letterModule : WeightModule D where
  obj := o.representation D
  Index := Ω
  p := o.weightBasis D

abbrev tensorPower : ℕ → WeightModule D := (o.letterModule D).tensorPower

variable {n : ℕ}

abbrev wordIndex (f : Fin n → Ω) : (o.tensorPower D n).Index :=
  (o.letterModule D).wordIndex f

theorem wordIndex_injective : Function.Injective (o.wordIndex D (n := n)) :=
  (o.letterModule D).wordIndex_injective

abbrev word (f : Fin n → Ω) : (o.tensorPower D n).obj.V := (o.letterModule D).word f

theorem word_succ (f : Fin (n+1) → Ω) :
    o.word D f = o.basis D (f 0) ⊗ₜ[k] o.word D (fun j => f j.succ) :=
  (o.letterModule D).word_succ f

theorem word_degree (f : Fin n → Ω) :
    (o.tensorPower D n).p.degree (o.wordIndex D f) = ∑ j, o.label (f j) :=
  (o.letterModule D).word_degree f

theorem word_weight (f : Fin n → Ω) :
    HasWeight D (o.tensorPower D n).obj (∑ j, o.label (f j)) (o.word D f) :=
  (o.letterModule D).word_weight f

omit [CharZero k] in
theorem dp_letter_zero (s : Half) (i : ι) (a : Ω) (j : ℕ)
    (hj : (if o.label a i = source s then 1 else 0) < j) :
    (o.representation D).ρ (dp D s i j) (o.basis D a) = 0 := by
  match j with
  | 0 => omega
  | 1 => rw [dp_one_basis, ite_eq_right (by split_ifs at hj <;> omega)]
  | _ + 2 => rw [dp_higher, LinearMap.zero_apply]

theorem word_killed (s : Half) (i : ι) (f : Fin n → Ω) (m : ℕ)
    (hm : (∑ p, if o.label (f p) i = source s then 1 else 0) < m) :
    (o.tensorPower D n).obj.ρ (dp D s i m) (o.word D f) = 0 := by
  exact (o.letterModule D).word_killed s i f m
    (bound := fun j => if o.label (f j) i = source s then 1 else 0)
    (fun j => o.dp_letter_zero D s i (f j)) hm

abbrev slotExp (s : Half) (i : ι) (f : Fin n → Ω) (p : Fin n) : ℤ :=
  (o.letterModule D).slotExp s i f p

/-- A single active slot determines the complete raising or lowering action. -/
theorem step_word (s : Half) (i : ι) (f g : Fin n → Ω) (p : Fin n)
    (hp : o.label (f p) i = source s) (hg : g p = o.reflect i (f p))
    (h : ∀ j, j ≠ p → o.label (f j) i ≠ source s ∧ g j = f j) :
    (o.tensorPower D n).obj.ρ (dp D s i 1) (o.word D f) =
      weight (D.param i) (o.slotExp D s i f p) • o.word D g := by
  refine (o.letterModule D).step_word s i f g p ?_ (fun j hj => ⟨?_, (h j hj).2⟩)
  · change (o.representation D).ρ _ (o.basis D _) = o.basis D _
    rw [dp_one_basis, ite_eq_left hp, hg]
  · intro m hm
    exact o.dp_letter_zero D s i (f j) m (by rwa [ite_eq_right (h j hj).1])

end CatLib.QuantumGroup.MinusculeOrbit
