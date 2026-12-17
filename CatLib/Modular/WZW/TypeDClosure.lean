/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:48:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDString
public import CatLib.Modular.WZW.TypeDExterior
public import CatLib.Modular.WZW.TypeDVectorClosure
public import CatLib.Modular.WZW.TypeDLevelOne
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # Even orthogonal WZW categories

At levels at least two, the vector rule suffices for closure since products
of spin generators are already in the semisimple range. At level one all
interior labels are minuscule and the affine rotation kills every wall line.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hk₂ : 2 ≤ k)
local notation "T" => D n hn
local notation "V" => vector hn hk

include hk₂ in
theorem vector_difference (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : Weight (T) (k+1)) : probeDifference hk a (V) f x = 0 :=
  difference_of_probes hn hk (kernel_probe hn hk₂) (fundamental_characters hn hk₂) a f e x

include hk₂ in
theorem vector_wall (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (i : Fin m) (hi : (T).level (f i).val = k+1) :
    (T).probeValue k ((f i).closedModule hk) 0 = 0 :=
  probeDifference_wall hk a (V) f i hi (vector_difference hn hk hk₂ a f e _)

include hk₂ in
theorem vector_retracts : VectorRetracts hn hk := by
  intro a c j hj
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hn hk).le)
  apply retract_of_probeDifference hk a (V) f e c _ (vector_difference hn hk hk₂ a f e _)
  rw [vector_verlinde hn hk, ite_eq_left (show ∃ i, c.degree = a.degree + step i from ⟨j,hj⟩)]
  exact one_ne_zero

theorem closed (hn : 4 ≤ n) (k : ℕ) : ((D n hn).longestAction k).SurvivingClosed := by
  match k with
  | 0 => exact ((D n hn).longestAction 0).survivingClosed_zero
  | 1 => exact ((D n hn).longestAction 1).survivingClosed_one_of_firstWall (firstWall hn)
  | r+2 =>
    have hk : 1 ≤ r+2 := by omega
    have hk₂ : 2 ≤ r+2 := by omega
    exact survivingClosed_of_shifts hn hk _ hk₂ (fun a _ f e =>
      vector_wall hn hk hk₂ a f e) (vector_retracts hn hk hk₂)

@[instance_reducible] def modular (hn : 4 ≤ n) (k : ℕ) :
    ModularTensorCategory ℂ (closed hn k).Supported :=
  (closed hn k).modular

theorem dimension (h : (T).LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  by_cases hl : k ≤ 1
  · exact h.minuscule_dimension _ ((x.minuscule_iff_of_simply_laced rfl).mpr (x.property.trans hl))
  have hk : 1 ≤ k := by omega
  have hk₂ : 2 ≤ k := by omega
  refine vector_induction hn hk (P := fun a => h.dimension a = (a.qdim : ℂ)) ?_
    (h.minuscule_dimension _ (by intro i; simp))
    (fun s => h.minuscule_dimension _ (spin_minuscule hn hk s)) x
  intro a b j hj ha
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (vector hn hk)
    (Nat.add_le_add a.property (vector_level hn hk).le)
  have eq := ratio_of_probeDifference hk a _ f e (multiplicityFree_minuscule hk _ (vector_minuscule hn hk)) b
    ((vector_verlinde hn hk a b).trans (ite_eq_left ⟨j,hj⟩))
    (vector_difference hn hk hk₂ a f e _)
  rw [probeValue_dimension h, probeValue_dimension h, ha] at eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') eq

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed hn k).characters (dimension hn _) a

end CatLib.WZW.TypeD
