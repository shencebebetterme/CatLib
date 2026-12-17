/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:31:20 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCString
public import CatLib.Modular.WZW.TypeCVectorClosure
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # The symplectic modular tensor category at all levels

The signed string calculation kills the affine-wall terms and produces
every allowed vector shift. Positive shifts reach the full alcove and
carry the Weyl dimension formula along them.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1

theorem vector_wall (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (i : Fin m) (hi : (T).level (f i).val = k+1) :
    (T).probeValue k ((f i).closedModule hk) 0 = 0 :=
  probeDifference_wall hk a (V) f i hi (vector_difference hn hk a f e _)

theorem vector_retracts : VectorRetracts hn hk := by
  intro a c j hj
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (exterior_level hn 1))
  apply retract_of_probeDifference hk a (V) f e c _ (vector_difference hn hk a f e _)
  rw [vector_verlinde hn hk, ite_eq_left (show ∃ i, c.degree = a.degree + step i from ⟨j,hj⟩)]
  exact one_ne_zero

include hk in
theorem survivingClosed (h : (T).LongestAction k) : h.SurvivingClosed :=
  survivingClosed_of_shifts hn hk h (fun a _ f e => vector_wall hn hk a f e) (vector_retracts hn hk)

theorem closed (hn : 2 ≤ n) (k : ℕ) : ((C n hn).longestAction k).SurvivingClosed := by
  cases k with
  | zero => exact ((C n hn).longestAction 0).survivingClosed_zero
  | succ k => exact survivingClosed hn (Nat.succ_pos k) _

@[instance_reducible] def modular (hn : 2 ≤ n) (k : ℕ) :
    ModularTensorCategory ℂ (closed hn k).Supported :=
  (closed hn k).modular

theorem dimension (h : (T).LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  refine dimension_of_column_ratios h (fun _ => rfl) ?_ x
  intro a b j hj
  have hk : 1 ≤ k := by
    have he : (b.val j : ℤ) = (a.val j : ℤ) + 1 := by
      have h := congrFun hj j
      simpa [Weight.degree, Pi.add_apply, columnStep] using h
    have le := ((T).coord_le_level b.val j).trans b.property
    omega
  obtain ⟨_,f,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (exterior hn hk 1)
    (Nat.add_le_add a.property (exterior_level hn 1))
  refine ratio_of_probeDifference hk a _ f d (multiplicityFree_minuscule hk _ (vector_minuscule hn hk)) b ?_
    (vector_difference hn hk a f d _)
  rw [vector_verlinde hn hk]
  exact ite_eq_left ⟨(true,j),hj⟩

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed hn k).characters (dimension hn _) a

end CatLib.WZW.TypeC
