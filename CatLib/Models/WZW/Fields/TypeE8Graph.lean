/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:22:46 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionWalk
public import CatLib.Models.WZW.Fields.TypeE8Dimension

/-! # The adjoint graph at and above level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "O" => Weight.vacuum E₈ k
local notation "L" => Weight E₈ k

open scoped Classical in
theorem graph (a c : L) (m : ℕ)
    (h : (if ∃ j, c.degree = a.degree + step j then (1:ℤ) else 0) +
        (if c = a then ((univ.filter fun i => a.val i ≠ 0).card : ℤ) -
          (if E₈.level a.val = k then 1 else 0) else 0) = m) :
    mult (V) a c = m := by
  apply Nat.cast_injective (R := ℂ)
  rw [mult_cast,adjoint_verlinde_all]
  have e := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at e
  exact e

theorem generating : Generating (V) := by
  intro P h hs
  refine adjoint_induction ?_ h
  intro a b j e p
  by_cases u : b = a
  · rwa [u]
  apply hs _ _ _ p
  rw [mult_ne,adjoint_verlinde hk a b u,ite_eq_left ⟨j,e⟩]
  exact one_ne_zero

theorem loop (a : L) (p : a ≠ O) (q : E₈.level a.val < k) :
    mult (V) a a ≠ 0 := by
  have e : ∃ i, a.val i ≠ 0 := by
    by_contra! n
    exact p (Subtype.ext (funext n))
  obtain ⟨i,r⟩ := e
  rw [mult_ne,adjoint_verlinde_self,ite_eq_right q.ne,sub_zero,Nat.cast_ne_zero]
  exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩⟩).ne'

theorem neighbor_level (a : L) (p : mult a (V) (V) ≠ 0) : E₈.level a.val ≤ 4 := by
  by_cases u : a = (V)
  · rw [u,adjoint_level]; decide
  rw [mult_comm,mult_ne,adjoint_verlinde hk a _ (Ne.symm u)] at p
  split at p
  · rename_i h
    obtain ⟨⟨b,j⟩,e⟩ := h
    have l := congrArg E₈.signedLevel e
    change E₈.signedLevel (fun i => ((V).val i : ℤ)) =
      E₈.signedLevel ((fun i => (a.val i : ℤ)) + step (b,j)) at l
    rw [map_add,signedLevel_cast,signedLevel_cast,adjoint_level] at l
    have q := step_level_le (false,j)
    have r := step_level_le (true,j)
    cases b <;> simp [step] at q r l <;> omega
  contradiction

end CatLib.WZW.TypeE8
