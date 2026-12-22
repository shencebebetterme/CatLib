/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:42:24 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGException

/-! # All character values at G₂ level one lie in the dimension field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 3*G₂.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)

private theorem labels (a : Weight G₂ 1) :
    a = ⟨![0,0],by decide⟩ ∨ a = ⟨![0,1],by decide⟩ := by
  have h := a.property
  rw [level_eq] at h
  have p : a.val 0 = 0 := by omega
  have q : a.val 1 = 0 ∨ a.val 1 = 1 := by omega
  rcases q with l|l
  · left
    apply Subtype.ext
    funext i
    change Fin 2 at i
    fin_cases i
    · exact p
    exact l
  right
  apply Subtype.ext
  funext i
  change Fin 2 at i
  fin_cases i
  · exact p
  exact l

private theorem fixes (a : Fin 15) (h : Preserves 15 a.val) (c : a.val.Coprime 15)
    (b : Weight G₂ 1) : form.Matches a.val b b := by
  have possible : ∀ i : Fin 15, i.val.Coprime 15 → Preserves 15 i.val →
      i.val = 1 ∨ i.val = 4 ∨ i.val = 11 ∨ i.val = 14 := by
    unfold Preserves
    decide +kernel
  rcases possible a c h with e|e|e|e <;> rw [e] <;> rcases labels b with rfl|rfl
  · exact ⟨[],by decide +kernel⟩
  · exact ⟨[],by decide +kernel⟩
  · exact ⟨[0],by decide +kernel⟩
  · exact ⟨[0,1,0,1,0,1,0,1,0],by decide +kernel⟩
  · exact ⟨[0,1,0,1,0,1,0],by decide +kernel⟩
  · exact ⟨[0,1,0],by decide +kernel⟩
  · exact ⟨[0,1,0,1,0,1],by decide +kernel⟩
  exact ⟨[0,1,0,1,0,1],by decide +kernel⟩

theorem level_one_verlinde : eigenvalueField G₂ 1 = realField 5 := by
  let := SimpleClass.fintype ℂ (W G₂ 1)
  let K := (fusionBasedRingData (C := W G₂ 1) ℂ).simpleFPField
  have lower : K ≤ eigenvalueField G₂ 1 := (field_bounds (t := G₂) (k := 1)).2.2
  have ha : eigenvalueField G₂ 1 ≤ algebraicClosure ℚ ℂ :=
    (form.upper (k := 1)).trans (adjoin_simple_le_iff.mpr (zeta_algebraic (by decide)))
  have eq : eigenvalueField G₂ 1 = K := by
    refine le_antisymm (fun x hx => mem_of_fixed_complex K (lower.trans ha) (ha hx) ?_) lower
    intro σ fix
    obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 15) σ
    have p := preserves σ (k := 1) (e := a.val) g
      (fun b => fix _ ((simple_le_iff _).mp le_rfl b))
    exact form.fixed (k := 1) σ g (fixes a p c) x hx
  exact eq.trans (level_one.2.trans (TypeE6.ten.symm.trans (SlTwo.SU2.odd_level 3 (by decide))))

end CatLib.WZW.TypeG
