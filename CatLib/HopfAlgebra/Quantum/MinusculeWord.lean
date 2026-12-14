module

public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.HopfAlgebra.Quantum.WeightHighest
import CatLib.HopfAlgebra.Quantum.DividedPowerStraightening

/-! # Simple root operators on tensor words

The order of any nonzero divided power is bounded by the number
of active letters in the word. If there is just one active letter,
the coefficient comes from the torus on the suffix for raising and
the inverse torus on the prefix for lowering.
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

/-- Right-associated tensor powers with an explicit unit at the end. -/
def tensorPower : ℕ → WeightModule D
  | 0 => WeightModule.unit D
  | n+1 => WeightModule.tensor (o.letterModule D) (tensorPower n)

/-- Basis index for a word in the orbit. -/
def wordIndex : {n : ℕ} → (Fin n → Ω) → (o.tensorPower D n).Index
  | 0, _ => ()
  | _+1, f => (f 0, wordIndex (fun i => f i.succ))

theorem wordIndex_injective {n : ℕ} :
    Function.Injective (o.wordIndex D (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    rw [wordIndex, wordIndex] at h
    have he := Prod.mk.inj h
    exact funext (Fin.cases he.1 (congrFun (ih he.2)))

variable {n : ℕ}

def word (f : Fin n → Ω) : (o.tensorPower D n).obj.V :=
  (o.tensorPower D n).p.basis (o.wordIndex D f)

theorem word_succ (f : Fin (n+1) → Ω) :
    o.word D f = o.basis D (f 0) ⊗ₜ[k] o.word D (fun j => f j.succ) :=
  Module.Basis.tensorProduct_apply _ _ _ _

theorem word_degree (f : Fin n → Ω) :
    (o.tensorPower D n).p.degree (o.wordIndex D f) = ∑ j, o.label (f j) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun j => f j.succ)]
    rfl

theorem word_weight (f : Fin n → Ω) :
    HasWeight D (o.tensorPower D n).obj (∑ j, o.label (f j)) (o.word D f) :=
  (o.word_degree D f) ▸ (o.tensorPower D n).p.toral (o.wordIndex D f)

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

theorem word_killed (s : Half) (i : ι) (f : Fin n → Ω) (m : ℕ)
    (hm : (∑ p, if o.label (f p) i = source s then 1 else 0) < m) :
    (o.tensorPower D n).obj.ρ (dp D s i m) (o.word D f) = 0 := by
  induction n generalizing m with
  | zero =>
    rw [Fin.sum_univ_zero] at hm
    let c : k := o.word D f
    change specializedAugmentation D (dp D s i m) * c = 0
    rw [counit_dp, ite_eq_right hm.ne', zero_mul]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hm
    rw [word_succ]
    refine kills_tensor D s i ?_ (ih (fun j => f j.succ)) hm
    intro j hj
    change (o.representation D).ρ (dp D s i j) (o.basis D (f 0)) = 0
    match j with
    | 0 => omega
    | 1 => rw [dp_one_basis, ite_eq_right (by split_ifs at hj <;> omega)]
    | _ + 2 => rw [dp_higher, LinearMap.zero_apply]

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

/-- The toral exponent for the active slot of a word. -/
def slotExp (s : Half) (i : ι) (f : Fin n → Ω) (p : Fin n) : ℤ :=
  ∑ j, if p < j then leftExp s (o.label (f j) i)
    else if j < p then rightExp s (o.label (f j) i) else 0

omit [CharZero k] [Fintype Ω] [DecidableEq Ω] in
private theorem slot_zero (s : Half) (i : ι) (f : Fin (n+1) → Ω) :
    o.slotExp D s i f 0 = leftExp s ((∑ j : Fin n, o.label (f j.succ)) i) := by
  cases s <;> simp [slotExp, Fin.sum_univ_succ, leftExp, Finset.sum_apply]

omit [CharZero k] [Fintype Ω] [DecidableEq Ω] in
private theorem slot_succ (s : Half) (i : ι) (f : Fin (n+1) → Ω) (p : Fin n) :
    o.slotExp D s i f p.succ =
      rightExp s (o.label (f 0) i) + o.slotExp D s i (fun j => f j.succ) p := by
  simp [slotExp, Fin.sum_univ_succ]

/-- A single active slot determines the complete raising or lowering action. -/
theorem step_word (s : Half) (i : ι) (f g : Fin n → Ω) (p : Fin n)
    (hp : o.label (f p) i = source s) (hg : g p = o.reflect i (f p))
    (h : ∀ j, j ≠ p → o.label (f j) i ≠ source s ∧ g j = f j) :
    (o.tensorPower D n).obj.ρ (dp D s i 1) (o.word D f) =
      weight (D.param i) (o.slotExp D s i f p) • o.word D g := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [o.word_succ D f, o.word_succ D g]
    let u := fun j : Fin n => f j.succ
    let v := fun j : Fin n => g j.succ
    have e := step_tensor D s i (o.toral_basis D (f 0)) (o.word_weight D u)
    refine e.trans ?_
    cases p using Fin.cases with
    | zero =>
      have huv : v = u := funext fun j => (h _ j.succ_ne_zero).2
      have hz := o.word_killed D s i u 1 (by
        rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (h _ j.succ_ne_zero).1)]
        decide)
      rw [dp_one_basis, ite_eq_left hp, hz, tmul_zero, smul_zero, add_zero, hg,
        slot_zero, show (fun j : Fin n => g j.succ) = u from huv]
    | succ p =>
      have hz := h 0 (Fin.succ_ne_zero p).symm
      have hu := ih u v p hp hg (fun j hj => h _ (mt Fin.succ_inj.mp hj))
      rw [dp_one_basis, ite_eq_right hz.1, zero_tmul, smul_zero, zero_add, hu, hz.2,
        tmul_smul, smul_smul, ← weight_add, slot_succ]

end CatLib.QuantumGroup.MinusculeOrbit
