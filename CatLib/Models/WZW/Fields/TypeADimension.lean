/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:55:02 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAVector

/-! # The dimension fields of type A by adding boxes -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1
open SlTwo (realField)
open MonoidalCategory
variable [Fintype (SimpleClass (W (A n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

/-- The vector generates all dimensions since every label can be reached by adding boxes. -/
theorem vector_field : (B).simpleFPField = ℚ⟮((V).qdim : ℂ)⟯ := by
  refine le_antisymm ((simple_le_iff _).mpr ?_)
    (adjoin_simple_le_iff.mpr ((simple_le_iff _).mp le_rfl _))
  let K := ℚ⟮((V).qdim : ℂ)⟯
  let M := quantumModel (T) k
  let D := dimensionSubcategory (C := W (T) k) ℂ K
  have mem (a : Weight (T) k) : D.property (M.line a) ↔ (a.qdim : ℂ) ∈ K := by
    unfold D
    rw [dimensionSubcategory_iff,← fusionFPDim_iso ℂ (M.repIso a),quantumModel_fpDim]
  refine column_induction (fun _ => rfl) (by simp) ?_
  intro a b j hj ha
  have e : b.degree = a.degree + eps (Fin.castSucc (n := n) j) := by
    rw [hj]
    congr 1
    ext i
    simp only [columnStep, eps, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  have p := quantumModel_verlinde_finrank (T) k (V) a b
  dsimp only at p
  rw [vector_verlinde hn hk,ite_eq_left ⟨_,e⟩] at p
  have h : Module.finrank ℂ (M.line b ⟶ M.line (V) ⊗ M.line a) = 1 := by
    exact_mod_cast p.symm
  have m : D.property (M.line (V) ⊗ M.line a) :=
    ObjectProperty.prop_tensor ((mem _).mpr (mem_adjoin_simple_self ℚ _)) ((mem _).mpr ha)
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq h.symm)
  let : Simple (M.line b) := Simple.of_iso (M.repIso b).symm
  let := mono_of_nonzero_from_simple hf
  exact (mem _).mp (D.property.prop_of_mono f m)

include hk in
theorem dimension_fields :
    (B).globalFPField = (if k=1 then ⊥ else realField κ) ∧
    (B).simpleFPField = (if k=1 then ⊥ else
      if Odd n ∧ Even κ then realField (2*κ) else realField κ) := by
  have e : κ = k+(n+1) := by rw [shiftedLevel,dualCoxeter_A]
  have h := vector_field hn hk
  rw [vector_qdim,SlTwo.sine_ratio_field (by omega : 0 < n+1) (by omega : n+1 < κ)] at h
  by_cases one : k = 1
  · have x : (B).simpleFPField = ⊥ := h.trans (ite_eq_left (by omega))
    rw [ite_eq_left one,ite_eq_left one,x]
    exact ⟨bot_unique ((B).globalFPField_le.trans_eq x),rfl⟩
  rw [ite_eq_right one,ite_eq_right one]
  constructor
  · have up := (field_bounds (t := T) (k := k)).1
    rw [show (T).lacing = 1 from rfl,one_mul] at up
    refine le_antisymm up ?_
    have lo := (global_le_iff _).mp le_rfl (V)
    rw [vector_qdim] at lo
    rw [← SlTwo.sine_ratio_sq_field (by omega : 1 < n+1) (by omega : n+1+1 < κ)]
    exact adjoin_simple_le_iff.mpr lo
  · rw [h,ite_eq_right (by omega : ¬ (n+1=1 ∨ n+1=κ-1))]
    by_cases hκ : Even κ
    · simp only [hκ,and_true,Nat.odd_iff,Nat.even_iff]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right (by tauto : ¬ (Odd n ∧ Even κ))]
      have eq := SlTwo.SU2.odd_level (κ-2) (by
        rw [Nat.odd_iff]; rw [Nat.even_iff] at hκ; omega)
      rw [Nat.sub_add_cancel (by omega)] at eq
      rw [eq,ite_self]

end CatLib.WZW.TypeA
