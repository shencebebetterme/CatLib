/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:11:15 +08:00
-/
module

public import CatLib.GroupTheory.Dihedral.Rotations
public import CatLib.GroupTheory.PerfectBicharacter

/-! # Complemented subgroups of the rotation group -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup
open scoped Classical
variable {n : ℕ} [NeZero n]
local notation "D" => DihedralGroup n

local notation "R" => rotations n
variable {U W : Subgroup (DihedralGroup n)}

theorem le_iff (hu : U ≤ R) (hw : W ≤ R) : U ≤ W ↔ Nat.card U ∣ Nat.card W := by
  refine ⟨Subgroup.card_dvd_of_le,fun d => ?_⟩
  have l : U.subgroupOf R ≤ W.subgroupOf R := by
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hu).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hw).toEquiv]
    exact d
  intro x hx
  exact l (show (⟨x,hu hx⟩ : R) ∈ U.subgroupOf R from hx)

omit [NeZero n] in
theorem divides (hu : U ≤ R) : Nat.card U ∣ n := by
  simpa only [card_rotations] using Subgroup.card_dvd_of_le hu

def rotor (n m : ℕ) : Subgroup (DihedralGroup n) := Subgroup.zpowers (r (n/m : ℕ))

theorem rotor_le (m : ℕ) : rotor n m ≤ R := Subgroup.zpowers_le.mpr (mem_rotations _)

theorem rotor_card {m : ℕ} (d : m ∣ n) : Nat.card (rotor n m) = m := by
  rw [rotor,Nat.card_zpowers,← r_one_pow,orderOf_pow,orderOf_r_one,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd d),Nat.div_div_self d (NeZero.ne n)]

theorem complement_iff (hu : U ≤ R) :
    (∃ W, U ⊓ W = ⊥ ∧ U ⊔ W = R) ↔ Nat.Coprime (Nat.card U) (n / Nat.card U) := by
  let := normal_of_le hu
  constructor
  · rintro ⟨W,d,t⟩
    have hw : W ≤ R := t ▸ (show W ≤ U ⊔ W from le_sup_right)
    have e := FinitePairing.product_order U W
    rw [d,t,Subgroup.card_bot,card_rotations,mul_one] at e
    rw [show n / Nat.card U = Nat.card W from (congrArg (· / Nat.card U) e).trans
      (Nat.mul_div_cancel_left _ Nat.card_pos)]
    let g := Nat.gcd (Nat.card U) (Nat.card W)
    have a := Nat.gcd_dvd_left (Nat.card U) (Nat.card W)
    have b := Nat.gcd_dvd_right (Nat.card U) (Nat.card W)
    have c : Nat.card (rotor n g) = g := rotor_card (a.trans (divides hu))
    have l : rotor n g ≤ U ⊓ W := le_inf
      ((le_iff (rotor_le g) hu).mpr (c.symm ▸ a))
      ((le_iff (rotor_le g) hw).mpr (c.symm ▸ b))
    rw [d] at l
    exact c.symm.trans (by rw [le_bot_iff.mp l,Subgroup.card_bot])
  intro h
  let W := rotor n (n / Nat.card U)
  have hw : W ≤ R := rotor_le _
  have c : Nat.card W = n / Nat.card U := rotor_card (Nat.div_dvd_of_dvd (divides hu))
  have d : U ⊓ W = ⊥ := (Subgroup.disjoint_of_coprime_natCard (by rw [c]; exact h)).eq_bot
  refine ⟨W,d,Subgroup.eq_of_le_of_card_ge (sup_le hu hw) ?_⟩
  have e := FinitePairing.product_order U W
  rw [d,Subgroup.card_bot,mul_one,c,Nat.mul_div_cancel' (divides hu)] at e
  rw [card_rotations,e]

end CatLib.Dihedral