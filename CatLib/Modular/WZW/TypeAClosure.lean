/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:19:47 +08:00
-/
module

public import CatLib.Modular.WZW.TypeAProbe
public import CatLib.Modular.WZW.ProbeIsolation
public import CatLib.Modular.WZW.TypeASummand
public import CatLib.Modular.WZW.TypeAVectorClosure
public import CatLib.Modular.WZW.AlcoveModular

/-! # Unconditional modularity in type A

Exterior probe interpolation on a vector product gives every interior
one-box summand, and kills the wall summands in the trace quotient.
The vector generates all fundamental lines, and hence the full alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1

include hk in
theorem selector_mem (a : Weight (T) k) (i : J) : selector hn a i ∈ (T).probeSpace k := by
  have eq : selector hn a i = ∑ r : Fin (n+2), evalPoint hn a i ^ r.val •
      (T).probeValue k (exterior hn hk r.val).integrableModule := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact selector_sum hn hk a i b
  rw [eq]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
    (mem_probeSpace _ ((exterior hn hk r.val).hasAlcoveCharacter_of_minuscule
      (exterior_minuscule hn hk r.val)))

section
variable (a : Weight (A n hn) k) {m : ℕ} (f : Fin m → Weight (A n hn) (k+1))
  (e : a.integrableModule ⊗ (exterior hn hk 1).integrableModule ≅
    ⨁ fun i => (f i).closedModule hk)
include e

theorem vector_support (x : Weight (T) (k+1))
    (hx : probeDifference hk a (V) f x ≠ 0) : ∃ j : J, x.degree = a.degree + eps j := by
  rcases probeDifference_support hk a (V) f x hx with ⟨i,rfl⟩ | ⟨c,rfl,hc⟩
  · exact vector_summand hn hk a _ _ (closed_inclusion_ne_zero hk a (V) f e i)
  rw [vector_verlinde hn hk] at hc
  by_contra he
  exact hc (ite_eq_right he)

theorem vector_difference (x : Weight (T) (k+1)) :
    probeDifference hk a (V) f x = 0 := by
  by_contra hx
  obtain ⟨j,hj⟩ := vector_support hn hk a f e x hx
  apply hx
  refine isolate_probe hk a (V) f e
    ((V).hasAlcoveCharacter_of_minuscule (exterior_minuscule hn hk 1)) x
    (selector_mem hn hk a j) ((selector_shift hn a x j j hj).mpr rfl) ?_
  intro y hy h
  obtain ⟨i,hi⟩ := vector_support hn hk a f e y hy
  obtain rfl := (selector_shift hn a y j i hi).mp h
  exact Weight.degree_injective (hi.trans hj.symm)

theorem vector_wall (i : Fin m) (hi : (T).level (f i).val = k+1) :
    (T).probeValue k ((f i).closedModule hk) 0 = 0 :=
  probeDifference_wall hk a (V) f i hi (vector_difference hn hk a f e _)

end

theorem vector_retracts : VectorRetracts hn hk := by
  intro a c j hj
  obtain ⟨m,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (exterior_level hn 1))
  apply retract_of_probeDifference hk a (V) f e c _ (vector_difference hn hk a f e _)
  rw [vector_verlinde hn hk, ite_eq_left (show ∃ i : J, c.degree = a.degree + eps i from ⟨j,hj⟩)]
  exact one_ne_zero

include hk in
theorem survivingClosed (h : (T).LongestAction k) : h.SurvivingClosed :=
  survivingClosed_of_shifts hn hk h (fun a _ f e => vector_wall hn hk a f e) (vector_retracts hn hk)

theorem closed (hn : 1 ≤ n) (k : ℕ) : ((A n hn).longestAction k).SurvivingClosed := by
  cases k with
  | zero => exact ((A n hn).longestAction 0).survivingClosed_zero
  | succ k => exact survivingClosed hn (Nat.succ_pos k) _

/-- The quantum-group modular tensor category for every rank and level of type A. -/
@[instance_reducible] def modular (hn : 1 ≤ n) (k : ℕ) :
    ModularTensorCategory ℂ (closed hn k).Supported :=
  (closed hn k).modular

end CatLib.WZW.TypeA
