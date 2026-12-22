/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:04:35 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Orbit
public import CatLib.Models.WZW.Fields.TypeFFields

/-! # E₈ dimension and Verlinde fields outside the exceptional levels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000
open SlTwo (realField)

theorem Preserves.exponents (a : Fin (N)) (h : Preserves (N) a.val) (c : a.val.Coprime (N))
    (hk' : 3 ≤ k) : a.val = 1 ∨ a.val + 1 = (N) ∨
    (k = 3 ∧ (a.val = 10 ∨ a.val = 23)) ∨ (k = 5 ∧ (a.val = 6 ∨ a.val = 29)) := by
  by_cases big : 7 ≤ k
  · have m : 37 ≤ (N) := by change 37 ≤ k+30; omega
    have u := h 1 (by omega)
    rw [mul_one,Nat.mod_eq_of_lt a.isLt] at u
    have large (i : ℕ) (hi : 30 ≤ i) : freq i = 0 := by
      simp [freq, show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬ i ≤ 7 by omega,
        show ¬ i ≤ 11 by omega,show ¬ i ≤ 13 by omega,show ¬ i ≤ 17 by omega,
        show ¬ i ≤ 19 by omega,show ¬ i ≤ 23 by omega,show ¬ i ≤ 29 by omega]
    unfold mult at u
    rw [large ((N)-1) (by omega),show freq 1 = 8 from rfl,add_zero] at u
    have bound (i : ℕ) (hi : freq i ≥ 8) : i = 1 := by
      have aux : ∀ i : Fin 30, freq i.val ≥ 8 → i.val = 1 := by decide +kernel
      by_cases x : 30 ≤ i
      · rw [large _ x] at hi; omega
      exact aux ⟨i,by omega⟩ hi
    by_cases r : 30 ≤ a.val
    · rw [large _ r,zero_add] at u
      have := bound _ u
      omega
    by_cases s : 30 ≤ (N) - a.val
    · rw [large _ s,add_zero] at u
      exact Or.inl (bound _ u)
    have check : ∀ i j : Fin 30, 37 ≤ i.val + j.val → freq i.val + freq j.val < 8 := by
      decide +kernel
    exact False.elim ((check ⟨a.val,by omega⟩ ⟨(N)-a.val,by omega⟩
      (by simp; omega)).not_ge u)
  have cases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have check : ∀ e : Fin 33, e.val.Coprime 33 →
        (∀ j : Fin 7, mult 33 j.val ≤ mult 33 (e.val*j.val%33)) →
        e.val = 1 ∨ e.val + 1 = 33 ∨ e.val = 10 ∨ e.val = 23 := by decide +kernel
    have t := check a c (fun j => h _ (by change j.val < 33; omega))
    change a.val = 1 ∨ a.val + 1 = 33 ∨ _
    omega
  · have check : ∀ e : Fin 34, e.val.Coprime 34 →
        (∀ j : Fin 7, mult 34 j.val ≤ mult 34 (e.val*j.val%34)) →
        e.val = 1 ∨ e.val + 1 = 34 := by decide +kernel
    have t := check a c (fun j => h _ (by change j.val < 34; omega))
    change a.val = 1 ∨ a.val + 1 = 34 ∨ _
    omega
  · have check : ∀ e : Fin 35, e.val.Coprime 35 →
        (∀ j : Fin 7, mult 35 j.val ≤ mult 35 (e.val*j.val%35)) →
        e.val = 1 ∨ e.val + 1 = 35 ∨ e.val = 6 ∨ e.val = 29 := by decide +kernel
    have t := check a c (fun j => h _ (by change j.val < 35; omega))
    change a.val = 1 ∨ a.val + 1 = 35 ∨ _
    omega
  · have check : ∀ e : Fin 36, e.val.Coprime 36 →
        (∀ j : Fin 7, mult 36 j.val ≤ mult 36 (e.val*j.val%36)) →
        e.val = 1 ∨ e.val + 1 = 36 := by decide +kernel
    have t := check a c (fun j => h _ (by change j.val < 36; omega))
    change a.val = 1 ∨ a.val + 1 = 36 ∨ _
    omega

variable [Fintype (SimpleClass (W .E₈ k))]
local notation "F" => fusionBasedRingData (C := W E₈ k) ℂ

theorem fields (h : 4 ≤ k) (ne : k ≠ 5) :
    (F).globalFPField = realField (N) ∧ (F).simpleFPField = realField (N) ∧
    eigenvalueField E₈ k = realField (N) := by
  have lo := (field_bounds (t := E₈) (k := k)).2.2
  have up := lo.trans real_upper
  have eq : (F).simpleFPField = realField (N) := by
    refine le_antisymm up (real_le_of_fixed (E₈.shiftedLevel_pos k) _ up ?_)
    intro σ fix
    obtain ⟨a,c,g⟩ := power_exists (E₈.shiftedLevel_pos k) σ
    have p := preserves σ (k := k) (e := a.val) g
      (fun a => fix _ ((simple_le_iff _).mp le_rfl a))
    rw [g]
    rcases p.exponents a c (by omega) with e|e|e|e
    · left; rw [e,pow_one]
    · right
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,e]
      exact (v_primitive k).pow_eq_one
    all_goals omega
  exact ⟨(global_eq (by omega)).trans eq,eq,le_antisymm real_upper (eq.symm.le.trans lo)⟩

end CatLib.WZW.TypeE8
