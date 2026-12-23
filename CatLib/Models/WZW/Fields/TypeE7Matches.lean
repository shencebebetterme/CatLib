/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:23:26 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Low

/-! # Galois action on the E₇ columns at levels two and three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
set_option synthInstance.maxSize 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₇.shiftedLevel k
local notation "N" => 2*E₇.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)

theorem two_cases (a : Weight E₇ 2) : (a = ⟨![0,0,0,0,0,0,0],by decide +kernel⟩) ∨
      (a = ⟨![0,0,0,0,0,0,1],by decide +kernel⟩) ∨
      (a = ⟨![0,0,0,0,0,0,2],by decide +kernel⟩) ∨
      (a = ⟨![0,0,0,0,0,1,0],by decide +kernel⟩) ∨
      (a = ⟨![0,1,0,0,0,0,0],by decide +kernel⟩) ∨
      (a = ⟨![1,0,0,0,0,0,0],by decide +kernel⟩) := by
  have le := a.property
  rw [level_eq] at le
  have aux : ∀ (i0 : Fin 2) (i1 : Fin 2) (i2 : Fin 1) (i3 : Fin 1) (i4 : Fin 1) (i5 : Fin 2) (i6 : Fin 3),
      2*i0.val+2*i1.val+3*i2.val+4*i3.val+3*i4.val+2*i5.val+i6.val ≤ 2 →
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![0,0,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![0,0,0,0,0,0,1]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![0,0,0,0,0,0,2]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![0,0,0,0,0,1,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![0,1,0,0,0,0,0]) ∨
      (![i0.val,i1.val,i2.val,i3.val,i4.val,i5.val,i6.val] = ![1,0,0,0,0,0,0]) := by decide +kernel
  have q := aux ⟨a.val 0,by omega⟩ ⟨a.val 1,by omega⟩ ⟨a.val 2,by omega⟩ ⟨a.val 3,by omega⟩ ⟨a.val 4,by omega⟩ ⟨a.val 5,by omega⟩ ⟨a.val 6,by omega⟩ le
  have iff_val (b : Weight E₇ _) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl,Subtype.ext⟩
  simp only [iff_val]
  have eq : a.val = ![a.val 0,a.val 1,a.val 2,a.val 3,a.val 4,a.val 5,a.val 6] := by
    funext j
    change Fin 7 at j
    fin_cases j <;> rfl
  change (a.val = ![0,0,0,0,0,0,0]) ∨
    (a.val = ![0,0,0,0,0,0,1]) ∨
    (a.val = ![0,0,0,0,0,0,2]) ∨
    (a.val = ![0,0,0,0,0,1,0]) ∨
    (a.val = ![0,1,0,0,0,0,0]) ∨
    (a.val = ![1,0,0,0,0,0,0])
  rw [eq]
  exact q

theorem two_matches (a : Weight E₇ 2) : form.Matches 9 a a := by
  have cases := two_cases a
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,2,3,1,2,0,3,4,3,1,5,4,3,1,2,0,3,2,4,3,1,5,4,6,5,4,3,1,2,0,3,2,4,3,5],by decide +kernel⟩
  · exact ⟨[1,2,0,3,1,2,0,4,5,4,3,1,2,0,3,2,4,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,6,5],by decide +kernel⟩
  · exact ⟨[1,2,0,3,1,2,0,4,5,4,3,1,2,0,3,2,4,6,5,4,3,1,2],by decide +kernel⟩
  · exact ⟨[0,1,2,3,2,4,3,1,2,0,3,4,5,4,3,1,2,0,3,2,4,3,1,5,4,6,5,4,3,1,2,0,3,2,4,3,
      1,5,4],by decide +kernel⟩
  · exact ⟨[0,1,2,3,1,2,0,3,2,4,3,1,2,0,3,2,5,4,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,2,0,
      6],by decide +kernel⟩
  exact ⟨[0,3,1,2,0,4,5,4,3,1,2,0,3,2,4,6,5,4,3],by decide +kernel⟩

private theorem moves (a : Fin 42) (c : a.val.Coprime 42)
    (ne : a.val ≠ 1) (ni : a.val ≠ 41) :
    ∃ b d : Weight E₇ 3, form.Matches a.val b d ∧ b ≠ d := by
  have aux : ∀ i : Fin 42, i.val.Coprime 42 → i.val ≠ 1 → i.val ≠ 41 →
      i.val = 5 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨
      i.val = 25 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 := by decide +kernel
  rcases aux a c ne ni with h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact ⟨⟨![0,0,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,1,0,0],by decide +kernel⟩,
      ⟨[0,1,2,0,4,3,5,4,3,1,2,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[1,3,2,0,4,3,1,2,3,4,5,4,3,1,2,0,3,2,4,3,6,5,4,3,1,2,0,3,2,4,3,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[2,3,1,2,0,3,4,3,2,5,4,3,1,2,0,3,2,4,6,5,4,3,1,2,3,4,5],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[2,0,3,1,2,3,4,3,1,2,5,4,3,1,2,0,3,2,4,3,1,5,4,3,6,5,4,3,1,2,0,3,
        2,4,3,5,4],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[1,2,0,3,1,4,3,1,2,0,3,2,4,3,5,4,3,2,0,6,5,4,3,2,0],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,3,1,2,3,4,5,4,3,1,2,0,3,2,4,3,1,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3,
        2,6,5,4,3,1],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,0,1,1],by decide +kernel⟩,
      ⟨[0,1,3,1,4,3,1,2,0,3,5,4,6,5,4,3,1,2,0,3,2,4,3,1,5,6],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,1,2,3,4,3,1,2,0,3,4,5,4,3,1,2,0,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,
        3,2,0,6],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,0],by decide +kernel⟩,⟨![0,1,0,0,0,0,1],by decide +kernel⟩,
      ⟨[0,2,0,3,2,0,4,3,2,0,5,4,3,1,2,0,6,5,4,3,1,2,0,3,2,4,3,1,5,4,6],by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨⟨![0,0,0,0,0,0,1],by decide +kernel⟩,⟨![0,0,0,0,1,0,0],by decide +kernel⟩,
      ⟨[3,1,2,0,3,2,4,3,1,2,0,3,2,4,5,4,3,1,2,0,3,2,4,5,6,5,4,3,1,2,0,3,
        2,4,5,6],by decide +kernel⟩,by decide +kernel⟩

theorem three_verlinde : eigenvalueField E₇ 3 = realField 42 := by
  have up : eigenvalueField E₇ 3 ≤ realField 42 := real_upper (k := 3)
  refine le_antisymm up (real_le_of_fixed (by decide : 0 < 42) _ up ?_)
  intro σ fix
  obtain ⟨a,c,g⟩ := power_exists (by decide : 0 < 42) σ
  by_cases e : a.val = 1
  · left; rw [g,e,pow_one]
  by_cases r : a.val = 41
  · right; apply eq_inv_of_mul_eq_one_left
    rw [g,r,← pow_succ]
    exact (v_primitive 3).pow_eq_one
  obtain ⟨b,d,p,h⟩ := moves a c e r
  exact False.elim (form.moved (k := 3) σ (e := a.val) g p h fix)

open scoped Classical in
theorem three_gap [Fintype (SimpleClass (W .E₇ 3))] :
    eigenvalueField E₇ 3 ≠ (fusionBasedRingData (C := W .E₇ 3) ℂ).simpleFPField := by
  obtain ⟨b,d,p,h⟩ := moves ⟨5,by decide⟩ (by decide) (by decide) (by decide)
  exact form.gap (e := 5) (by decide)
    ⟨[0,1,2,0,3,1,2,0,3,2,4,3,5,4,3,1,2,3,6,5,4,3,1,2,0,3,2,4,3,1,5,4,3],by decide +kernel⟩ p h

end CatLib.WZW.TypeE7
