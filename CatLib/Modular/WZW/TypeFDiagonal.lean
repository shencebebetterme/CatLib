/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:17 +08:00
-/
module

public import CatLib.Modular.WZW.DiagonalMultiplicity
public import CatLib.Modular.WZW.TypeFZero

/-! # Diagonal multiplicity in the F₄ vector product

Only the nonzero short Dynkin coordinates of the left factor can
contribute. Each supplies at most one scalar through the corresponding
raising operator on the zero-weight space of the 26-dimensional module.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType CategoryTheory MonoidalCategory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k : ℕ} (hk : 1 ≤ k) (a : Weight .F₄ k)

theorem diagonal_bound :
    finrank ℂ (a.integrableModule ⟶ a.integrableModule ⊗ (vector hk).integrableModule) ≤
      (if a.val 2 = 0 then 0 else 1) + (if a.val 3 = 0 then 0 else 1) := by
  obtain ⟨L,inj,hz,he⟩ := Weight.diagonal_embedding hk a (vector hk)
  let node : Bool → Fin 4 := fun j => if j then 2 else 3
  let J := {j : Bool // a.val (node j) ≠ 0}
  let U := LinearMap.pi (fun j : J => (zeroCoord hk (node j.val)).comp L)
  have h : Function.Injective U := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    have all (j : Bool) : zeroCoord hk (node j) (L f) = 0 := by
      by_cases hj : a.val (node j) = 0
      · exact zeroCoord_of_killed hk _ _ (he _ hj f)
      · exact congrFun hf ⟨j,hj⟩
    exact inj ((zero_injective hk _ (hz f) (all true) (all false)).trans (map_zero _).symm)
  refine (LinearMap.finrank_le_finrank_of_injective h).trans_eq ?_
  rw [finrank_pi_fintype]
  simp only [finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one]
  unfold J
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
  simp [node]

end CatLib.WZW.TypeF
