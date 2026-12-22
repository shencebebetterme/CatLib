/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:41:34 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGLow

/-! # The extra exception at G₂ level four and the quadratic fields -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k
variable [Fintype (SimpleClass (W t k))]
local notation "F" => fusionBasedRingData (C := W t k) ℂ

theorem ScaledForm.gap (A : ScaledForm t d) {e : ℕ} (c : (d*κ).Coprime e)
    (fix : A.Matches e (Weight.vacuum t k) (Weight.vacuum t k))
    {a b : Weight t k} (move : A.Matches e a b) (n : a ≠ b) :
    eigenvalueField t k ≠ (F).simpleFPField := by
  have pos := Nat.mul_pos A.pos (t.shiftedLevel_pos k)
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism pos c
  have g : σ.toRingEquiv (zeta (d*κ)) = zeta (d*κ) ^ e :=
    h _ (Complex.isPrimitiveRoot_exp _ pos.ne').pow_eq_one
  intro eq
  apply A.moved σ.toRingEquiv g move n
  rw [eq]
  change (F).simpleFPField ≤ fixedBy σ.toRingEquiv
  obtain ⟨w,hw⟩ := fix
  refine (simple_le_iff _).mpr fun x => ?_
  rw [← t.character_qdim k x]
  exact A.action σ.toRingEquiv g _ _ w hw x

end CatLib.WZW

namespace CatLib.WZW.TypeG
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 3*G₂.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)
theorem level_one [Fintype (SimpleClass (W .G₂ 1))] :
    (fusionBasedRingData (C := W .G₂ 1) ℂ).globalFPField = ℚ⟮(√5 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .G₂ 1) ℂ).simpleFPField = ℚ⟮(√5 : ℂ)⟯ := by
  have h : 1 ≤ 1 := by decide
  obtain ⟨v,g⟩ := generates h
  rw [g,v]
  have p := sqrt_field (vector h).qdim_pos 2 1 5 (by decide) (by decide) (by
    norm_num
    exact level_one_square)
  norm_num at p
  exact ⟨p,p⟩

theorem level_three [Fintype (SimpleClass (W .G₂ 3))] :
    (fusionBasedRingData (C := W .G₂ 3) ℂ).globalFPField = ℚ⟮(√21 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .G₂ 3) ℂ).simpleFPField = ℚ⟮(√21 : ℂ)⟯ := by
  have h : 1 ≤ 3 := by decide
  obtain ⟨v,g⟩ := generates h
  rw [g,v]
  have p := sqrt_field (vector h).qdim_pos 2 3 21 (by decide) (by decide) (by
    norm_num
    exact level_three_square)
  norm_num at p
  exact ⟨p,p⟩

theorem level_four [Fintype (SimpleClass (W .G₂ 4))] :
    (fusionBasedRingData (C := W .G₂ 4) ℂ).globalFPField = ℚ⟮(√6 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .G₂ 4) ℂ).simpleFPField = ℚ⟮(√6 : ℂ)⟯ := by
  have h : 1 ≤ 4 := by decide
  obtain ⟨v,g⟩ := generates h
  rw [g,v]
  have p := sqrt_field (vector h).qdim_pos 1 2 6 (by decide) (by decide) (by
    norm_num
    exact level_four_square)
  norm_num at p
  exact ⟨p,p⟩

theorem level_four_qdim : (vector (k := 4) (by decide)).qdim = 2 + √6 := by
  have h := level_four_square
  have p := (vector (k := 4) (by decide)).qdim_pos
  have e : 0 ≤ (vector (k := 4) (by decide)).qdim - 2 := by nlinarith
  rw [← h,Real.sqrt_sq e]
  ring

theorem level_four_gap [Fintype (SimpleClass (W .G₂ 4))] :
    eigenvalueField G₂ 4 ≠ (fusionBasedRingData (C := W .G₂ 4) ℂ).simpleFPField := by
  refine form.gap (e := 5) (a := ⟨![2,0],by decide⟩) (b := ⟨![0,1],by decide⟩)
    (by decide) ?_ ?_ ?_
  · exact ⟨[0,1,0],by decide +kernel⟩
  · exact ⟨[0],by decide +kernel⟩
  decide

theorem counterexample : eigenvalueField G₂ 4 = realField 24 ∧
    realField 24 ≠ ℚ⟮(√6 : ℂ)⟯ := by
  let := SimpleClass.fintype ℂ (W G₂ 4)
  have eq := verlinde (by decide : 2 ≤ 4)
  exact ⟨eq,fun h => level_four_gap (eq.trans (h.trans level_four.2.symm))⟩

end CatLib.WZW.TypeG
