/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:59:05 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Canonical
public import CatLib.HopfAlgebra.HigherIndicators.Words

/-! # Tensor powers and Sweedler powers in the matrix coalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open Words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
local notation "M" => LinearMap.toMatrixAlgEquiv b
attribute [local instance] dualHopfAlgebra

def coeff : Matrix ι ι D := Matrix.of fun i j =>
  toConv ((b.coord i).comp ((LinearMap.applyₗ (R := k) (b j)).comp π.toLinearMap))

local notation "C" => coeff k π b

omit [FiniteDimensional k H] in
theorem coeff_apply (i j : ι) (x : H) : ((C) i j).ofConv x = (M) (π x) i j := by
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

omit [FiniteDimensional k H] in
theorem coeff_power (m : ℕ) (i j : ι) (x : H) :
    (((C)^m) i j).ofConv x = (M) (π ((P) m x)) i j := by
  induction m generalizing i j x with
  | zero =>
    have e : (P) 0 x = algebraMap k H (counit (R := k) x) := LinearMap.convOne_apply _
    rw [e,AlgHom.commutes,AlgEquiv.commutes,pow_zero,Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j <;> simp [Matrix.one_apply,h,LinearMap.convOne_apply]
  | succ m ih =>
    let r := ℛ k x
    rw [HopfIndicator.power_succ k H m r,map_sum,map_sum,Matrix.sum_apply,pow_succ,
      Matrix.mul_apply]
    have sum (s : ι → D) : (∑ i, s i).ofConv x = ∑ i, (s i).ofConv x :=
      map_sum ((LinearMap.applyₗ (R := k) (M₂ := k) x).comp
        (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap) s _
    rw [sum]
    simp only [r.convMul_apply,ih,coeff_apply,map_mul,Matrix.mul_apply]
    rw [Finset.sum_comm]

omit [FiniteDimensional k H] in
theorem coeff_pow_eq (m : ℕ) :
    (C)^m = 1 ↔ ∀ x : H, π ((P) m x) = π ((P) 0 x) := by
  rw [← pow_zero (C)]
  constructor
  · intro h x
    apply (M).injective
    ext i j
    rw [← coeff_power,← coeff_power,h]
  · intro h
    exact Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun x => by
      rw [coeff_power,coeff_power,h])

theorem coeff_order : orderOf (C) = moduleExponent k π := by
  have eq (m : ℕ) : orderOf (C) ∣ m ↔ moduleExponent k π ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one,coeff_pow_eq,exponent_test]
  exact Nat.dvd_antisymm ((eq _).mpr dvd_rfl) ((eq _).mp dvd_rfl)

theorem coeff_comul (i j : ι) : comul (R := k) ((C) i j) =
    ∑ r, (C) i r ⊗ₜ[k] (C) r j := by
  apply (dualPair k H).injective
  apply TensorProduct.ext'
  intro x y
  rw [dual_comul,dualComul_apply,map_sum,LinearMap.sum_apply]
  simp only [dualPair_tmul,coeff_apply,map_mul,Matrix.mul_apply]

theorem entry_comul (m : ℕ) (v w : Fin m → ι) :
    comul (R := k) (entry (C) v w) =
      ∑ z : Fin m → ι, entry (C) v z ⊗ₜ[k] entry (C) z w := by
  induction m with
  | zero => simp [Bialgebra.comul_one]; rfl
  | succ m ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective v
    obtain ⟨⟨j,w⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective w
    change comul (R := k) (entry (C) (front i v) (front j w)) =
      ∑ z, entry (C) (front i v) z ⊗ₜ[k] entry (C) z (front j w)
    rw [entry_front,Bialgebra.comul_mul,coeff_comul,ih,sum_front]
    simp only [entry_front,Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_comm]

omit [FiniteDimensional k H] in
theorem entry_one (m : ℕ) (v w : Fin m → ι) :
    (entry (C) v w).ofConv 1 = if v = w then 1 else 0 := by
  induction m with
  | zero => simp [Subsingleton.elim v w, LinearMap.convOne_apply]
  | succ m ih =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective v
    obtain ⟨⟨j,w⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective w
    have e : front i v = front j w ↔ i = j ∧ v = w :=
      by
        let e := Fin.consEquiv (n := m) (fun _ => ι)
        change e (i,v) = e (j,w) ↔ _
        rw [e.injective.eq_iff,Prod.mk.injEq]
    change (entry (C) (front i v) (front j w)).ofConv 1 = if front i v = front j w then 1 else 0
    rw [entry_front,LinearMap.convMul_apply,Bialgebra.comul_one,Algebra.TensorProduct.one_def,TensorProduct.map_tmul,
      LinearMap.mul'_apply,ih,coeff_apply,map_one,map_one,Matrix.one_apply]
    simp only [e]
    split_ifs <;> simp_all

def tensorMatrix (m : ℕ) : H →ₗ[k] Matrix (Fin m → ι) (Fin m → ι) k where
  toFun x := Matrix.of fun v w => (entry (C) v w).ofConv x
  map_add' x y := Matrix.ext fun v w => map_add (entry (C) v w).ofConv x y
  map_smul' a x := Matrix.ext fun v w => map_smul (entry (C) v w).ofConv a x

/-- Matrix of the tensor power representation in the word basis. -/
def tensorRep (m : ℕ) : H →ₐ[k] Matrix (Fin m → ι) (Fin m → ι) k := by
  refine AlgHom.ofLinearMap (tensorMatrix k π b m) ?_ ?_
  · exact Matrix.ext fun v w => (entry_one k π b m v w).trans Matrix.one_apply.symm
  · intro x y
    ext v w
    change (entry (C) v w).ofConv (x*y) = _
    rw [← dualComul_apply k H,← dual_comul,entry_comul,map_sum,LinearMap.sum_apply,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => dualPair_tmul ..

theorem tensorRep_apply (m : ℕ) (x : H) (v w : Fin m → ι) :
    tensorRep k π b m x v w = (entry (C) v w).ofConv x := rfl

end CatLib.HigherIndicator
