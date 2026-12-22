/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:55:23 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFLow

/-! # All character values at F₄ level one lie in the dimension field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 2*F₄.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)

private theorem labels (a : Weight F₄ 1) :
    a = ⟨![0,0,0,0],by decide⟩ ∨ a = ⟨![0,0,0,1],by decide⟩ := by
  have h := a.property
  rw [level_eq] at h
  have p : a.val 0 = 0 := by omega
  have r : a.val 1 = 0 := by omega
  have t : a.val 2 = 0 := by omega
  have q : a.val 3 = 0 ∨ a.val 3 = 1 := by omega
  rcases q with l|l
  · left
    apply Subtype.ext
    funext i
    change Fin 4 at i
    fin_cases i
    · exact p
    · exact r
    · exact t
    exact l
  right
  apply Subtype.ext
  funext i
  change Fin 4 at i
  fin_cases i
  · exact p
  · exact r
  · exact t
  exact l

private theorem fixes (a : Fin 20) (h : Preserves 20 a.val) (c : a.val.Coprime 20)
    (b : Weight F₄ 1) : form.Matches a.val b b := by
  have possible : ∀ i : Fin 20, i.val.Coprime 20 → Preserves 20 i.val →
      i.val = 1 ∨ i.val = 9 ∨ i.val = 11 ∨ i.val = 19 := by
    unfold Preserves
    decide +kernel
  rcases possible a c h with e|e|e|e <;> rw [e] <;> rcases labels b with rfl|rfl
  · exact ⟨[],by decide +kernel⟩
  · exact ⟨[],by decide +kernel⟩
  · exact ⟨[0,1,0,3,2,1,0,2,1,2,3],by decide +kernel⟩
  · exact ⟨[0,2,1,0,3,2,1,0,2,1,2,3,2],by decide +kernel⟩
  · exact ⟨[2,1,0,2,1,2,3,2,1,0,2,1,2],by decide +kernel⟩
  · exact ⟨[1,0,2,1,2,3,2,1,0,2,1],by decide +kernel⟩
  · exact ⟨[0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3],by decide +kernel⟩
  exact ⟨[0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3],by decide +kernel⟩

theorem level_one [Fintype (SimpleClass (W .F₄ 1))] :
    (fusionBasedRingData (C := W .F₄ 1) ℂ).globalFPField = realField 5 ∧
    (fusionBasedRingData (C := W .F₄ 1) ℂ).simpleFPField = realField 5 := by
  obtain ⟨h,e⟩ := generates (k := 1) le_rfl
  rw [e,h,vector_one,qint,SlTwo.sine_ratio_field (by decide) (by decide)]
  norm_num

open Real in
theorem level_three [Fintype (SimpleClass (W .F₄ 3))] :
    (fusionBasedRingData (C := W .F₄ 3) ℂ).globalFPField = ℚ⟮(√6 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .F₄ 3) ℂ).simpleFPField = ℚ⟮(√6 : ℂ)⟯ := by
  obtain ⟨h,e⟩ := generates (k := 3) (by decide)
  rw [e,h,vector_three,Complex.ofReal_add,Complex.ofReal_ofNat,and_self]
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (add_mem (by norm_num) (mem_adjoin_simple_self ℚ _))
  refine adjoin_simple_le_iff.mpr ?_
  have m := mem_adjoin_simple_self ℚ (3+(√6 : ℂ))
  simpa using sub_mem m (show (3 : ℂ) ∈ ℚ⟮3+(√6 : ℂ)⟯ by norm_num)

theorem level_one_verlinde : eigenvalueField F₄ 1 = realField 5 := by
  let := SimpleClass.fintype ℂ (W F₄ 1)
  let K := (fusionBasedRingData (C := W F₄ 1) ℂ).simpleFPField
  have lower : K ≤ eigenvalueField F₄ 1 := (field_bounds (t := F₄) (k := 1)).2.2
  have ha : eigenvalueField F₄ 1 ≤ algebraicClosure ℚ ℂ :=
    (form.upper (k := 1)).trans (adjoin_simple_le_iff.mpr (zeta_algebraic (by decide)))
  have eq : eigenvalueField F₄ 1 = K := by
    refine le_antisymm (fun x hx => mem_of_fixed_complex K (lower.trans ha) (ha hx) ?_) lower
    intro σ fix
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 20) σ
    have p := preserves σ (k := 1) (e := a.val) g
      (fun b => fix _ ((simple_le_iff _).mp le_rfl b))
    exact form.fixed (k := 1) σ g (fixes a p c) x hx
  exact eq.trans level_one.2

end CatLib.WZW.TypeF
