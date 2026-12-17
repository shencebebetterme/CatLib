/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:11:07 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGString
public import CatLib.Modular.WZW.ClosedBalancing
public import CatLib.Modular.WZW.TypeGVectorClosure
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # The modular tensor category of G₂ at every level

Joint tests by the seven-dimensional module and the twist identify every
summand of the vector product that survives in the trace quotient.
The vector steps generate the alcove starting with the vacuum.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => G₂
local notation "V" => vector hk

theorem vector_difference (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : Weight (T) (k+1)) : probeDifference hk a (V) f x = 0 :=
  difference_of_balancing hk (fun a _ f d => closed_balancing hk a (V) f d) a f e x

theorem vector_wall (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (i : Fin m) (hi : (T).level (f i).val = k+1) :
    (T).probeValue k ((f i).closedModule hk) 0 = 0 :=
  probeDifference_wall hk a (V) f i hi (vector_difference hk a f e _)

theorem vector_retracts : VectorRetracts hk := by
  intro a c j hj
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hk).le)
  apply retract_of_probeDifference hk a (V) f e c _ (vector_difference hk a f e _)
  exact (vector_edge hk a c j hj) ▸ one_ne_zero

theorem closed (k : ℕ) : ((G₂).longestAction k).SurvivingClosed := by
  match k with
  | 0 => exact ((G₂).longestAction 0).survivingClosed_zero
  | r+1 =>
    have hk : 1 ≤ r+1 := by omega
    exact survivingClosed_of_shifts hk _ (fun a _ f e =>
      vector_wall hk a f e) (vector_retracts hk)

@[instance_reducible] def modular (k : ℕ) :
    ModularTensorCategory ℂ (closed k).Supported :=
  (closed k).modular

theorem dimension (h : G₂.LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  refine vector_induction (P := fun a => h.dimension a = (a.qdim : ℂ)) ?_
    (h.minuscule_dimension _ (by intro i; simp)) x
  intro a b j hj ha
  have hk : 1 ≤ k := by
    by_contra! hk
    have same (c : Weight G₂ k) : c.val = 0 :=
      funext fun i => Nat.eq_zero_of_le_zero ((G₂.coord_le_level c.val i).trans
        (c.property.trans (by omega)))
    have eq : a = b := Subtype.ext ((same a).trans (same b).symm)
    subst b
    exact step_ne_zero j (left_eq_add.mp hj)
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (vector hk)
    (Nat.add_le_add a.property (vector_level hk).le)
  have eq := ratio_of_probeDifference hk a _ f e (vector_multiplicity hk) b
    (vector_edge hk a b j hj)
    (vector_difference hk a f e _)
  rw [probeValue_dimension h, probeValue_dimension h, ha] at eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') eq

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed k).characters (dimension _) a

end CatLib.WZW.TypeG
