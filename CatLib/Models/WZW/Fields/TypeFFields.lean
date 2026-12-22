/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:47:41 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFOrbit

/-! # The F₄ dimension and Verlinde fields outside the small levels -/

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


theorem Preserves.generic {e : ℕ} (h : Preserves (N) e) (a : Fin (N))
    (c : a.val.Coprime (N)) (hk' : k = 2 ∨ 5 ≤ k) (ha : e = a.val) :
    (e : ℤ) ≡ 1 [ZMOD (N : ℕ)] ∨ (e : ℤ) ≡ -1 [ZMOD (N : ℕ)] := by
  subst e
  by_cases big : 8 ≤ k
  · exact h.rigid (by change 33 < 2*(k+9); omega)
  have t : k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · have aux : ∀ i : Fin 22, i.val.Coprime 22 → Preserves 22 i.val →
        (i.val : ℤ) ≡ 1 [ZMOD 22] ∨ (i.val : ℤ) ≡ -1 [ZMOD 22] := by
      unfold Preserves
      decide +kernel
    exact aux a c h
  · have aux : ∀ i : Fin 28, i.val.Coprime 28 → Preserves 28 i.val →
        (i.val : ℤ) ≡ 1 [ZMOD 28] ∨ (i.val : ℤ) ≡ -1 [ZMOD 28] := by
      unfold Preserves
      decide +kernel
    exact aux a c h
  · have aux : ∀ i : Fin 30, i.val.Coprime 30 → Preserves 30 i.val →
        (i.val : ℤ) ≡ 1 [ZMOD 30] ∨ (i.val : ℤ) ≡ -1 [ZMOD 30] := by
      unfold Preserves
      decide +kernel
    exact aux a c h
  · have aux : ∀ i : Fin 32, i.val.Coprime 32 → Preserves 32 i.val →
        (i.val : ℤ) ≡ 1 [ZMOD 32] ∨ (i.val : ℤ) ≡ -1 [ZMOD 32] := by
      unfold Preserves
      decide +kernel
    exact aux a c h

theorem special_move (a : Fin (N)) (p : Preserves (N) a.val) (hk' : k = 3 ∨ k = 4)
    (cop : a.val.Coprime (N)) :
    a.val = 1 ∨ a.val + 1 = (N) ∨
      ∃ b c : Weight F₄ k, form.Matches a.val b c ∧ b ≠ c := by
  rcases hk' with rfl|rfl
  · have aux : ∀ i : Fin 24, i.val.Coprime 24 → Preserves 24 i.val →
        i.val = 1 ∨ i.val+1 = 24 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 := by
      unfold Preserves
      decide +kernel
    rcases aux a cop p with h|h|h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals right; right; rw [h]
    · exact ⟨⟨![0,1,0,0],by decide⟩,⟨![0,0,0,1],by decide⟩,
        ⟨[0,1,3,2,1,0,2,1,3,2,1,0],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![0,0,1,0],by decide⟩,⟨![0,0,0,0],by decide⟩,
        ⟨[0,1,0,2,1,0,2,3,2,1,0,2],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![0,0,1,0],by decide⟩,⟨![0,0,0,0],by decide⟩,
        ⟨[0,1,0,3,2,1,0,2,1,2],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![0,1,0,0],by decide⟩,⟨![0,0,0,1],by decide⟩,
        ⟨[1,0,2,1,2,3,2,1,0,2,1,2],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![1,0,0,0],by decide⟩,⟨![0,0,0,3],by decide⟩,
        ⟨[2,1,3,2,1,0,2,1,3],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![1,0,0,0],by decide⟩,⟨![0,0,0,3],by decide⟩,
        ⟨[0,2,1,2,3,2],by decide +kernel⟩,by decide⟩
  · have aux : ∀ i : Fin 26, i.val.Coprime 26 → Preserves 26 i.val →
        i.val = 1 ∨ i.val+1 = 26 ∨ i.val = 5 ∨ i.val = 21 := by
      unfold Preserves
      decide +kernel
    rcases aux a cop p with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals right; right; rw [h]
    · exact ⟨⟨![1,0,0,0],by decide⟩,⟨![0,0,0,4],by decide⟩,
        ⟨[0,2,1,3,2,1],by decide +kernel⟩,by decide⟩
    · exact ⟨⟨![0,0,0,4],by decide⟩,⟨![1,0,0,0],by decide⟩,
        ⟨[1,2,1,0,3,2],by decide +kernel⟩,by decide⟩

variable [Fintype (SimpleClass (W .F₄ k))]
local notation "F" => fusionBasedRingData (C := W F₄ k) ℂ

theorem generic (hk' : k = 2 ∨ 5 ≤ k) :
    (F).globalFPField = realField (N) ∧ (F).simpleFPField = realField (N) := by
  have up := (field_bounds (t := F₄) (k := k)).2.2.trans real_upper
  have eq : (F).simpleFPField = realField (N) := by
    refine le_antisymm up (real_le_of_fixed (by change 0 < 2*(k+9); omega) _ up ?_)
    intro σ fix
    obtain ⟨a,c,h⟩ := power_exists (by change 0 < 2*(k+9); omega : 0 < (N)) σ
    have p := preserves σ (k := k) (e := a.val) h
      (fun a => fix _ ((simple_le_iff _).mp le_rfl a))
    rw [h]
    exact alternatives (k := k) (p.generic a c hk' rfl)
  exact ⟨(generates (by omega : 1 ≤ k)).2.symm.trans eq,eq⟩

omit [Fintype (SimpleClass (W .F₄ k))] in
theorem verlinde (hk' : 2 ≤ k) : eigenvalueField F₄ k = realField (N) := by
  let := SimpleClass.fintype ℂ (W F₄ k)
  have lower := (field_bounds (t := F₄) (k := k)).2.2
  by_cases gen : k = 2 ∨ 5 ≤ k
  · exact le_antisymm real_upper ((generic gen).2.symm.le.trans lower)
  refine le_antisymm real_upper (real_le_of_fixed (by change 0 < 2*(k+9); omega) _ real_upper ?_)
  intro σ fix
  obtain ⟨a,c,h⟩ := power_exists (by change 0 < 2*(k+9); omega : 0 < (N)) σ
  have p := preserves σ (k := k) (e := a.val) h
    (fun a => fix _ (lower ((simple_le_iff _).mp le_rfl a)))
  rcases special_move a p (by omega) c with e|e|⟨b,d,r,ne⟩
  · left; rw [h,e,pow_one]
  · right
    rw [h]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,e]
    exact (v_primitive k).pow_eq_one
  exact False.elim (form.moved (k := k) σ h r ne fix)

end CatLib.WZW.TypeF
