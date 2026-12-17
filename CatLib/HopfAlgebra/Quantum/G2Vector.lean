/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:19:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerWeights
public import Mathlib.LinearAlgebra.StdBasis

/-! # The seven-dimensional representation of the quantum group of type G₂

The weights, in descending order, are the six short roots and zero.
The six lowering arrows have colors 1, 0, 1, 1, 0, 1. Only the middle
string has length two, and we normalize its middle weight by using
the divided-power basis. We check the full presentation over any field
with admissible parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.G2Vector
open Lusztig
set_option backward.isDefEq.respectTransparency false

/-- The Dynkin coordinates. Node zero is long. -/
def label : Fin 7 → Fin 2 → ℤ :=
  ![![0,1], ![1,-1], ![-1,2], ![0,0], ![1,-2], ![-1,1], ![0,-1]]

/-- Successor in the direction of a raising or lowering operator. -/
def next : Half → Fin 7 → Fin 7
  | .pos => ![0,0,1,2,3,4,5]
  | .neg => ![1,2,3,4,5,6,6]

/-- An arrow of color `i` starts at `a` in direction `s`. -/
def active : Half → Fin 2 → Fin 7 → Bool
  | .pos, 0 => ![false,false,true,false,false,true,false]
  | .pos, 1 => ![false,true,false,true,true,false,true]
  | .neg, 0 => ![false,true,false,false,true,false,false]
  | .neg, 1 => ![true,false,true,true,false,true,false]

/-- The support of the second divided power. -/
def twice (s : Half) (i : Fin 2) (a : Fin 7) : Bool :=
  active s i a && active s i (next s a)

variable {k : Type*} [Field k] (D : Datum k (Fin 2))

theorem coord (h : D.A = CartanMatrix.G₂.transpose) (s : Half) (i : Fin 2)
    (a : Fin 7) (ha : active s i a) :
    label (next s a) = label a + displacement D s i 1 := by
  funext j
  simp only [Pi.add_apply, displacement, h]
  revert j ha a i
  cases s <;> decide

/-- The central basis vector has arrow coefficient [2]. -/
def factor (R : Type*) [CommRing R] (u : R) (a : Fin 7) : R :=
  if a = 3 then u else 1

def step (s : Half) (i : Fin 2) : Module.End k (Fin 7 → k) :=
  (Pi.basisFun k (Fin 7)).constr k fun a =>
    if active s i a then
      factor k (quantumInteger k (D.param i) 2) a • Pi.basisFun k (Fin 7) (next s a)
    else 0

theorem step_basis (s : Half) (i : Fin 2) (a : Fin 7) :
    step D s i (Pi.basisFun k (Fin 7) a) =
      if active s i a then
        factor k (quantumInteger k (D.param i) 2) a • Pi.basisFun k (Fin 7) (next s a)
      else 0 := (Pi.basisFun k (Fin 7)).constr_basis k _ _

theorem step_sq_basis (s : Half) (i : Fin 2) (a : Fin 7) :
    (step D s i ^ 2) (Pi.basisFun k (Fin 7) a) =
      if twice s i a then
        quantumInteger k (D.param i) 2 • Pi.basisFun k (Fin 7) (next s (next s a))
      else 0 := by
  have hm : twice s i a → a ≠ 3 ∧ next s a = 3 := by
    revert i a
    cases s <;> decide
  rw [sq, Module.End.mul_apply, step_basis]
  by_cases e : twice s i a
  · obtain ⟨h₁,h₂⟩ := hm e
    obtain ⟨e₁,e₂⟩ := Bool.and_eq_true _ _ |>.mp e
    rw [ite_eq_left e, ite_eq_left e₁, map_smul, step_basis, ite_eq_left e₂]
    simp [factor, h₁, h₂]
  · rw [ite_eq_right e]
    simp only [twice, Bool.and_eq_true] at e
    split
    next ha => rw [map_smul, step_basis, ite_eq_right (fun hb => e ⟨ha,hb⟩), smul_zero]
    · rw [map_zero]

theorem step_cube (s : Half) (i : Fin 2) : step D s i ^ 3 = 0 := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  have h : twice s i a → ¬ active s i (next s (next s a)) := by
    revert i a
    cases s <;> decide
  rw [pow_succ', Module.End.mul_apply, step_sq_basis, LinearMap.zero_apply]
  split
  next e => rw [map_smul, step_basis, ite_eq_right (h e), smul_zero]
  · rw [map_zero]

private theorem long_sq (s : Half) : step D s 0 ^ 2 = 0 := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  have h : ¬ twice s 0 a := by revert a; cases s <;> decide
  rw [step_sq_basis, ite_eq_right h, LinearMap.zero_apply]

private theorem long_triple (s : Half) : step D s 0 * step D s 1 * step D s 0 = 0 := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  have h : active s 0 a → active s 1 (next s a) → ¬ active s 0 (next s (next s a)) := by
    revert a
    cases s <;> decide
  rw [Module.End.mul_apply, Module.End.mul_apply, step_basis, LinearMap.zero_apply]
  split
  next e =>
    rw [map_smul, step_basis]
    split
    next f => rw [map_smul, map_smul, step_basis, ite_eq_right (h e f), smul_zero, smul_zero]
    · simp
  · simp

private theorem short_middle (s : Half) : step D s 1 ^ 2 * step D s 0 * step D s 1 ^ 2 = 0 := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  have h : twice s 1 a → ¬ twice s 1 (next s (next s (next s a))) := by
    revert a
    cases s <;> decide
  rw [Module.End.mul_apply, Module.End.mul_apply, step_sq_basis, LinearMap.zero_apply]
  split
  next e =>
    rw [map_smul, step_basis]
    split
    · rw [map_smul, map_smul, step_sq_basis, ite_eq_right (h e), smul_zero, smul_zero]
    · simp
  · simp

private theorem step_serre (h : D.A = CartanMatrix.G₂.transpose) (s : Half)
    (i j : Fin 2) (hij : i ≠ j) :
    serre (D.param i) (D.mult i j) (step D s i) (step D s j) = 0 := by
  rw [serre_expansion]
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by revert hij i j; decide) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> refine Finset.sum_eq_zero fun l _ => ?_
  · rw [show D.mult 0 1 = 1 by rw [Datum.mult, h]; rfl]
    by_cases h₁ : 2 ≤ 1 + 1 - l
    · rw [pow_eq_zero_of_le h₁ (long_sq D s), zero_mul, zero_mul, smul_zero]
    by_cases h₂ : 2 ≤ l
    · rw [pow_eq_zero_of_le h₂ (long_sq D s), mul_zero, smul_zero]
    rw [show 1 + 1 - l = 1 by omega, show l = 1 by omega, pow_one (step D s 0),
      long_triple, smul_zero]
  · rw [show D.mult 1 0 = 3 by rw [Datum.mult, h]; rfl]
    by_cases h₁ : 3 ≤ 3 + 1 - l
    · rw [pow_eq_zero_of_le h₁ (step_cube D s 1), zero_mul, zero_mul, smul_zero]
    by_cases h₂ : 3 ≤ l
    · rw [pow_eq_zero_of_le h₂ (step_cube D s 1), mul_zero, smul_zero]
    rw [show 3 + 1 - l = 2 by omega, show l = 2 by omega, short_middle, smul_zero]

private theorem cross (i j : Fin 2) (hij : i ≠ j) :
    step D .pos i * step D .neg j = step D .neg j * step D .pos i := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  have h : (active .neg j a → ¬ active .pos i (next .neg a)) ∧
      (active .pos i a → ¬ active .neg j (next .pos a)) := by
    revert a hij i j
    decide
  rw [Module.End.mul_apply, Module.End.mul_apply, step_basis, step_basis]
  trans 0
  · split
    next e => rw [map_smul, step_basis, ite_eq_right (h.1 e), smul_zero]
    · rw [map_zero]
  · split
    next e => rw [map_smul, step_basis, ite_eq_right (h.2 e), smul_zero]
    · rw [map_zero]

/-- The toral action on our seven weight spaces. -/
def diagonal (i : Fin 2) (q : kˣ) : Module.End k (Fin 7 → k) :=
  (Pi.basisFun k (Fin 7)).constr k fun a => weight q (label a i) • Pi.basisFun k (Fin 7) a

theorem diagonal_basis (i : Fin 2) (q : kˣ) (a : Fin 7) :
    diagonal i q (Pi.basisFun k (Fin 7) a) = weight q (label a i) • Pi.basisFun k (Fin 7) a :=
  (Pi.basisFun k (Fin 7)).constr_basis k _ _

private theorem diagonal_inv (i : Fin 2) (q : kˣ) :
    diagonal i q * diagonal i q⁻¹ = 1 := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  rw [Module.End.mul_apply, diagonal_basis, map_smul, diagonal_basis,
    smul_smul, weight_inv, ← weight_add, neg_add_cancel, weight_zero,
    one_smul, Module.End.one_apply]

private theorem diagonal_step (h : D.A = CartanMatrix.G₂.transpose) (s : Half) (i j : Fin 2) :
    diagonal i (D.param i) * step D s j =
      weight (D.param i) (displacement D s j 1 i) • (step D s j * diagonal i (D.param i)) := by
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    diagonal_basis, map_smul, step_basis]
  split
  next ha =>
    rw [map_smul, diagonal_basis, coord D h s j a ha, Pi.add_apply, weight_add]
    simp only [smul_smul, mul_comm, mul_assoc]
  · simp

private theorem commutator (i : Fin 2) :
    step D .pos i * step D .neg i - step D .neg i * step D .pos i =
      D.coeff i • (diagonal i (D.param i) - diagonal i (D.param i)⁻¹) := by
  have e (b : ℤ) : D.coeff i * (weight (D.param i) b - weight (D.param i) (-b)) =
      quantumInteger k (D.param i) b := by
    rw [quantumInteger, weight_eq, weight_eq, Datum.coeff, div_eq_mul_inv, mul_comm]
  have z (q : kˣ) : quantumInteger k q 0 = 0 := by simp [quantumInteger]
  apply (Pi.basisFun k (Fin 7)).ext
  intro a
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, diagonal_basis, diagonal_basis, weight_inv,
    ← sub_smul, smul_smul, e, Module.End.mul_apply, Module.End.mul_apply]
  fin_cases i <;> fin_cases a <;>
    simp [-Pi.basisFun_apply, step_basis, label, active, next, factor, z, quantumInteger_neg, quantumInteger_one]

/-- Explicit action of the Chevalley and toral generators. -/
def generator : Generator (Fin 2) → Module.End k (Fin 7 → k)
  | .E i => step D .pos i
  | .F i => step D .neg i
  | .K i => diagonal i (D.param i)
  | .Kinv i => diagonal i (D.param i)⁻¹

theorem relations (h : D.A = CartanMatrix.G₂.transpose) : Relations D (generator D) where
  inv_right i := diagonal_inv i (D.param i)
  inv_left i := by simpa [generator] using diagonal_inv i (D.param i)⁻¹
  torus i j := by
    apply (Pi.basisFun k (Fin 7)).ext
    intro a
    simp only [generator, Module.End.mul_apply, diagonal_basis, map_smul, smul_smul]
    rw [mul_comm]
  pos i j := by simpa [generator, Datum.w, displacement] using diagonal_step D h .pos i j
  neg i j := by
    rw [D.w_inv, weight_inv]
    simpa [generator, displacement] using diagonal_step D h .neg i j
  comm i := commutator D i
  cross := cross D
  serreE := step_serre D h .pos
  serreF := step_serre D h .neg

def action (h : D.A = CartanMatrix.G₂.transpose) :
    U D →ₐ[k] Module.End k (Fin 7 → k) := lift D _ (relations D h)

@[simp] theorem action_gen (h : D.A = CartanMatrix.G₂.transpose) (i : Generator (Fin 2)) :
    action D h (gen D i) = generator D i := lift_gen _ _ _ _

end CatLib.QuantumGroup.G2Vector
