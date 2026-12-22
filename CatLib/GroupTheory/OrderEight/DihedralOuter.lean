/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:29:49 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.DihedralKlein

/-! # The nontrivial outer automorphism of the square -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup ScalarCocycle
open scoped IsMulCommutative
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local notation "D" => DihedralGroup 4
local notation "z" => (r 2 : DihedralGroup 4)

local notation "τ" => translation (1 : ZMod 4)

theorem generators (p q : MulAut (D)) (u : p (r 1) = q (r 1)) (v : p (sr 0) = q (sr 0)) :
    p = q := by
  have e (i : ZMod 4) : p (r i) = q (r i) := by
    simpa only [← map_pow,r_pow,one_mul,ZMod.natCast_zmod_val] using congrArg (· ^ i.val) u
  apply MulEquiv.ext
  rintro (i|i)
  · exact e i
  · simpa using (show p (sr 0*r i) = q (sr 0*r i) by rw [map_mul,map_mul,v,e])

theorem normal_forms (u v : D) (n : u*u ≠ 1) (m : u*v ≠ v*u) :
    ∃ g : D, (u = g*r 1*g⁻¹ ∧ v = g*sr 0*g⁻¹) ∨
      (u = g*r 1*g⁻¹ ∧ v = g*sr 1*g⁻¹) := by
  revert n m
  cases u with
  | r i | sr i =>
    cases v with
    | r j | sr j => fin_cases i <;> fin_cases j <;> decide

theorem outer_cases (f : MulAut (D)) :
    outer (D) f = 1 ∨ outer (D) f = outer (D) (τ) := by
  have n : f (r 1)*f (r 1) ≠ 1 := by
    rw [← map_mul,ne_eq,map_eq_one_iff _ f.injective]; decide
  have m : f (r 1)*f (sr 0) ≠ f (sr 0)*f (r 1) := by
    rw [← map_mul,← map_mul,ne_eq,f.injective.eq_iff]; decide
  obtain ⟨g,⟨u,v⟩|⟨u,v⟩⟩ := normal_forms _ _ n m
  · exact .inl ((outer_eq_one _).mpr ⟨g,generators _ _ u v⟩)
  · have h : f = MulAut.conj g * τ := generators _ _ u v
    right
    rw [h,map_mul,(outer_eq_one _).mpr ⟨g,rfl⟩,one_mul]

theorem translation_outer : outer (D) (τ) ≠ 1 := by
  intro h
  obtain ⟨g,e⟩ := (outer_eq_one _).mp h
  have t : sr (1 : ZMod 4) = g*sr 0*g⁻¹ := DFunLike.congr_fun e (sr 0)
  revert t
  cases g with
  | r i | sr i => fin_cases i <;> decide

theorem card_outer_four : Nat.card (OuterAut (D)) = 2 := by
  let f (b : Bool) : OuterAut (D) := if b then outer (D) (τ) else 1
  have bij : Function.Bijective f := by
    constructor
    · rintro (_|_) (_|_) <;> simp [f,translation_outer,Ne.symm translation_outer]
    · intro o
      obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := D)).range) o
      rcases outer_cases p with e|e
      · exact ⟨false,e.symm⟩
      · exact ⟨true,e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp

end CatLib.Dihedral