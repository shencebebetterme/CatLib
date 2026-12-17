/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:47:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Solve
public import CatLib.Modular.WZW.TypeE7VectorClosure
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # The modular tensor category of E₇ at every level

The minuscule tensor rule gives closure after discarding the first
affine wall. The dimension comparison and orthogonality identify the
characters on the full alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => E₇
local notation "V" => vector hk

theorem vector_difference (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : Weight (T) (k+1)) : probeDifference hk a (V) f x = 0 :=
  (all_rows hk a).2 f e x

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

theorem closed (k : ℕ) : ((E₇).longestAction k).SurvivingClosed := by
  match k with
  | 0 => exact ((E₇).longestAction 0).survivingClosed_zero
  | r+1 =>
    have hk : 1 ≤ r+1 := by omega
    exact survivingClosed_of_shifts hk _ (fun a _ f e =>
      vector_wall hk a f e) (vector_retracts hk)

@[instance_reducible] def modular (k : ℕ) :
    ModularTensorCategory ℂ (closed k).Supported :=
  (closed k).modular

theorem dimension (h : E₇.LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  by_cases hk : 1 ≤ k
  · rw [← probeValue_dimension h]
    exact (all_rows hk x).1
  have he : x = Weight.vacuum _ _ := Subtype.ext (funext fun i =>
    Nat.eq_zero_of_le_zero ((E₇.coord_le_level x.val i).trans (x.property.trans (by omega))))
  subst x
  exact h.minuscule_dimension _ (by intro i; simp)

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed k).characters (dimension _) a

end CatLib.WZW.TypeE7
