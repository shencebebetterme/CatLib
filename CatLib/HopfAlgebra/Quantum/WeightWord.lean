/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:34:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightHighest
import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Simple root operators on tensor words

The order of any nonzero divided power is bounded by the sum
of the bounds on individual letters. If there is just one active letter,
the coefficient comes from the torus on the suffix for raising and
the inverse torus on the prefix for lowering.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [CharZero k] (D : Datum k ι)

theorem kills_tensor (s : Half) (i : ι) {m l r : ℕ}
    {X Y : FiniteModuleRep k (Specialized D)} {x : X.V} {y : Y.V}
    (hx : ∀ j > l, X.ρ (dp D s i j) x = 0) (hy : ∀ j > r, Y.ρ (dp D s i j) y = 0)
    (hm : l+r < m) :
    (FiniteModuleRep.tensor X Y).ρ (dp D s i m) (x ⊗ₜ[k] y) = 0 := by
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D s i m)) = _
  cases s
  · rw [coproduct_pos, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have he := Finset.mem_antidiagonal.mp hp
    rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply]
    by_cases h : l < p.1
    · rw [hx _ h, zero_tmul, smul_zero]
    · rw [map_mul, Module.End.mul_apply, hy _ (by omega), map_zero, tmul_zero, smul_zero]
  · rw [coproduct_neg, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have he := Finset.mem_antidiagonal.mp hp
    rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply]
    by_cases h : l < p.1
    · rw [map_mul, Module.End.mul_apply, hx _ h, map_zero, zero_tmul, smul_zero]
    · rw [hy _ (by omega), tmul_zero, smul_zero]

def leftExp : Half → ℤ → ℤ
  | .pos, a => a
  | .neg, _ => 0

def rightExp : Half → ℤ → ℤ
  | .pos, _ => 0
  | .neg, a => -a

theorem step_tensor (s : Half) (i : ι) {X Y : FiniteModuleRep k (Specialized D)}
    {x : X.V} {y : Y.V} {a b : ι → ℤ} (hx : HasWeight D X a x) (hy : HasWeight D Y b y) :
    (FiniteModuleRep.tensor X Y).ρ (dp D s i 1) (x ⊗ₜ[k] y) =
      weight (D.param i) (leftExp s (b i)) • (X.ρ (dp D s i 1) x ⊗ₜ[k] y) +
      weight (D.param i) (rightExp s (a i)) • (x ⊗ₜ[k] Y.ρ (dp D s i 1) y) := by
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D s i 1)) = _
  cases s
  · rw [coproduct_pos, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, weight_zero, leftExp, rightExp, hy i, tmul_smul, add_comm]
  · rw [coproduct_neg, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, weight_zero, leftExp, rightExp, hx.inv D i, smul_tmul',
      add_comm]

end CatLib.QuantumGroup.MinusculeOrbit

namespace CatLib.QuantumGroup.Lusztig.WeightModule
open MinusculeOrbit TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι} (X : WeightModule D)

/-- Right-associated tensor powers with an explicit unit at the end. -/
def tensorPower : ℕ → WeightModule D
  | 0 => WeightModule.unit D
  | n+1 => WeightModule.tensor X (tensorPower n)

/-- Basis index for a word in the given basis. -/
def wordIndex : {n : ℕ} → (Fin n → X.Index) → (X.tensorPower n).Index
  | 0, _ => PUnit.unit
  | _+1, f => (f 0, wordIndex (fun i => f i.succ))

theorem wordIndex_injective {n : ℕ} :
    Function.Injective (X.wordIndex (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    rw [wordIndex, wordIndex] at h
    have he := Prod.mk.inj h
    exact funext (Fin.cases he.1 (congrFun (ih he.2)))

variable {n : ℕ}

def word (f : Fin n → X.Index) : (X.tensorPower n).obj.V :=
  (X.tensorPower n).p.basis (X.wordIndex f)

theorem word_succ (f : Fin (n+1) → X.Index) :
    X.word f = X.p.basis (f 0) ⊗ₜ[k] X.word (fun j => f j.succ) :=
  Module.Basis.tensorProduct_apply _ _ _ _

theorem word_degree (f : Fin n → X.Index) :
    (X.tensorPower n).p.degree (X.wordIndex f) = ∑ j, X.p.degree (f j) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun j => f j.succ)]
    rfl

theorem word_weight (f : Fin n → X.Index) :
    HasWeight D (X.tensorPower n).obj (∑ j, X.p.degree (f j)) (X.word f) :=
  (X.word_degree f) ▸ (X.tensorPower n).p.toral (X.wordIndex f)

theorem word_killed (s : Half) (i : ι) (f : Fin n → X.Index) (m : ℕ)
    {bound : Fin n → ℕ} (h : ∀ p j, bound p < j → X.obj.ρ (dp D s i j) (X.p.basis (f p)) = 0)
    (hm : (∑ p, bound p) < m) :
    (X.tensorPower n).obj.ρ (dp D s i m) (X.word f) = 0 := by
  induction n generalizing m with
  | zero =>
    rw [Fin.sum_univ_zero] at hm
    let c : k := X.word f
    change specializedAugmentation D (dp D s i m) * c = 0
    rw [counit_dp, ite_eq_right hm.ne', zero_mul]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hm
    rw [word_succ]
    exact kills_tensor D s i (h 0) (fun l => ih (fun j => f j.succ) l (bound := fun j => bound j.succ)
      (fun j => h j.succ)) hm

/-- The toral exponent for the active slot of a word. -/
def slotExp (s : Half) (i : ι) (f : Fin n → X.Index) (p : Fin n) : ℤ :=
  ∑ j, if p < j then leftExp s (X.p.degree (f j) i)
    else if j < p then rightExp s (X.p.degree (f j) i) else 0

omit [CharZero k] in
private theorem slot_zero (s : Half) (i : ι) (f : Fin (n+1) → X.Index) :
    X.slotExp s i f 0 = leftExp s ((∑ j : Fin n, X.p.degree (f j.succ)) i) := by
  cases s <;> simp [slotExp, Fin.sum_univ_succ, leftExp, Finset.sum_apply]

omit [CharZero k] in
private theorem slot_succ (s : Half) (i : ι) (f : Fin (n+1) → X.Index) (p : Fin n) :
    X.slotExp s i f p.succ =
      rightExp s (X.p.degree (f 0) i) + X.slotExp s i (fun j => f j.succ) p := by
  simp [slotExp, Fin.sum_univ_succ]

/-- A single active slot determines the complete raising or lowering action. -/
theorem step_word (s : Half) (i : ι) (f g : Fin n → X.Index) (p : Fin n)
    (hp : X.obj.ρ (dp D s i 1) (X.p.basis (f p)) = X.p.basis (g p))
    (h : ∀ j, j ≠ p → (∀ m > 0, X.obj.ρ (dp D s i m) (X.p.basis (f j)) = 0) ∧ g j = f j) :
    (X.tensorPower n).obj.ρ (dp D s i 1) (X.word f) =
      weight (D.param i) (X.slotExp s i f p) • X.word g := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [X.word_succ f, X.word_succ g]
    let u := fun j : Fin n => f j.succ
    let v := fun j : Fin n => g j.succ
    have e := step_tensor D s i (X.p.toral (f 0)) (X.word_weight u)
    refine e.trans ?_
    cases p using Fin.cases with
    | zero =>
      have huv : v = u := funext fun j => (h _ j.succ_ne_zero).2
      have hz := X.word_killed s i u 1 (bound := fun _ => 0)
        (fun j => (h _ j.succ_ne_zero).1) (by simp)
      rw [hp, hz, tmul_zero, smul_zero, add_zero, slot_zero, show (fun j : Fin n => g j.succ) = u from huv]
    | succ p =>
      have hz := h 0 (Fin.succ_ne_zero p).symm
      have hu := ih u v p hp (fun j hj => h _ (mt Fin.succ_inj.mp hj))
      rw [hz.1 1 (by decide), zero_tmul, smul_zero, zero_add, hu, hz.2,
        tmul_smul, smul_smul, ← weight_add, slot_succ]

end CatLib.QuantumGroup.Lusztig.WeightModule
