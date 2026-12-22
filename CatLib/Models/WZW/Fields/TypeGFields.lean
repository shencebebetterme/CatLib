/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:39:11 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGOrbit

/-! # The generic G₂ dimension fields and all Verlinde fields from level two -/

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

theorem Preserves.generic {e : ℕ} (h : Preserves (N) e)
    (hk' : k = 2 ∨ 5 ≤ k) :
    (e : ℤ) ≡ 1 [ZMOD (N : ℕ)] ∨ (e : ℤ) ≡ -1 [ZMOD (N : ℕ)] := by
  rcases hk' with rfl|l
  · have aux : ∀ j : Fin 18, Preserves 18 j.val →
        (j.val : ℤ) ≡ 1 [ZMOD 18] ∨ (j.val : ℤ) ≡ -1 [ZMOD 18] := by
      unfold Preserves
      decide +kernel
    have eq : (e : ℤ) ≡ ((e%18 : ℕ) : ℤ) [ZMOD (18 : ℕ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq e 18).symm
    have hp : Preserves 18 (e%18) := by
      intro i
      obtain ⟨j,p⟩ := h i
      exact ⟨j,(eq.symm.mul_right _).trans p⟩
    exact (aux ⟨e%18,Nat.mod_lt _ (by decide)⟩ hp).imp eq.trans eq.trans
  exact h.rigid (by change 25 < 3*(k+4); omega)

theorem alternatives {e : ℕ}
    (h : (e : ℤ) ≡ 1 [ZMOD (N : ℕ)] ∨ (e : ℤ) ≡ -1 [ZMOD (N : ℕ)]) :
    v k ^ e = v k ∨ v k ^ e = (v k)⁻¹ := by
  have aux (i : ℤ) (hi : (e : ℤ) ≡ i [ZMOD (N : ℕ)]) : v k ^ e = v k ^ i := by
    rw [Int.modEq_iff_dvd,← (v_primitive k).zpow_eq_one_iff_dvd,zpow_sub₀ (v_ne_zero k),
      zpow_natCast,div_eq_one_iff_eq (pow_ne_zero _ (v_ne_zero k))] at hi
    exact hi.symm
  rcases h with p|p
  · exact Or.inl ((aux _ p).trans (zpow_one _))
  exact Or.inr ((aux _ p).trans (zpow_neg_one _))

theorem special (a : Fin (N)) (p : Preserves (N) a.val) (hk' : k = 3 ∨ k = 4)
    (cop : a.val.Coprime (N)) :
    a.val = 1 ∨ a.val + 1 = (N) ∨
      ∃ b c : Weight G₂ k, form.Matches a.val b c ∧ b ≠ c := by
  rcases hk' with rfl|rfl
  · have aux : ∀ i : Fin 21, i.val.Coprime 21 → Preserves 21 i.val →
        i.val = 1 ∨ i.val+1 = 21 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 16 ∨ i.val = 17 := by
      unfold Preserves
      decide +kernel
    rcases aux a cop p with h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals right; right; rw [h]
    · exact ⟨⟨![0,3],by decide⟩,⟨![0,1],by decide⟩,
        ⟨[0,1],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![1,0],by decide⟩,⟨![0,1],by decide⟩,
        ⟨[0,1,0,1,0,1,0,1],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![1,0],by decide⟩,⟨![0,1],by decide⟩,
        ⟨[0,1],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![0,3],by decide⟩,⟨![0,1],by decide⟩,
        ⟨[0,1,0,1,0,1,0,1],by decide +kernel⟩,by decide⟩
  have aux : ∀ i : Fin 24, i.val.Coprime 24 → Preserves 24 i.val →
      i.val = 1 ∨ i.val+1 = 24 ∨ i.val = 5 ∨ i.val = 19 := by
    unfold Preserves
    decide +kernel
  rcases aux a cop p with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals right; right; rw [h]
  · exact ⟨⟨![2,0],by decide⟩,⟨![0,1],by decide⟩,⟨[0],by decide +kernel⟩,by decide⟩
  exact ⟨⟨![2,0],by decide⟩,⟨![0,1],by decide⟩,⟨[0,1,0,1,0,1,0],by decide +kernel⟩,by decide⟩

variable [Fintype (SimpleClass (W .G₂ k))]
local notation "F" => fusionBasedRingData (C := W G₂ k) ℂ

theorem generic (hk' : k = 2 ∨ 5 ≤ k) :
    (F).globalFPField = realField (N) ∧ (F).simpleFPField = realField (N) := by
  have up := (field_bounds (t := G₂) (k := k)).2.2.trans real_upper
  have eq : (F).simpleFPField = realField (N) := by
    refine le_antisymm up (real_le_of_fixed (by change 0 < 3*(k+4); omega) _ up ?_)
    intro σ fix
    obtain ⟨a,_,h⟩ := power_exists (by change 0 < 3*(k+4); omega : 0 < (N)) σ
    have p := preserves σ (k := k) (e := a.val) h
      (fun a => fix _ ((simple_le_iff _).mp le_rfl a))
    rw [h]
    exact alternatives (k := k) (p.generic hk')
  exact ⟨(generates (by omega : 1 ≤ k)).2.symm.trans eq,eq⟩

omit [Fintype (SimpleClass (W .G₂ k))] in
theorem verlinde (hk' : 2 ≤ k) : eigenvalueField G₂ k = realField (N) := by
  let := SimpleClass.fintype ℂ (W G₂ k)
  have lower := (field_bounds (t := G₂) (k := k)).2.2
  by_cases gen : k = 2 ∨ 5 ≤ k
  · exact le_antisymm real_upper ((generic gen).2.symm.le.trans lower)
  refine le_antisymm real_upper (real_le_of_fixed (by change 0 < 3*(k+4); omega) _ real_upper ?_)
  intro σ fix
  obtain ⟨a,c,h⟩ := power_exists (by change 0 < 3*(k+4); omega : 0 < (N)) σ
  have p := preserves σ (k := k) (e := a.val) h
    (fun a => fix _ (lower ((simple_le_iff _).mp le_rfl a)))
  rcases special a p (by omega) c with e|e|⟨b,d,r,ne⟩
  · left; rw [h,e,pow_one]
  · right
    rw [h]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,e]
    exact (v_primitive k).pow_eq_one
  exact False.elim (form.moved (k := k) σ h r ne fix)

end CatLib.WZW.TypeG
