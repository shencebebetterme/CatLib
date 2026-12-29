/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:39:25 +08:00
-/
module

public import CatLib.Models.SlTwo.E7Coefficient
public import CatLib.Models.SlTwo.RacahComparison
public import CatLib.Models.SlTwo.EvenSector
import all Mathlib.Data.List.Sort

/-! # Recoupling for the three summands of the E₇ algebra

Outside the square of the middle weight, the nonzero coefficients
on these summands reduce to a triangle with a vacuum input. In the
remaining three-by-three block all but the central entry reduce to
a vacuum contraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E7
open Racah
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
abbrev I := Weight 16
def support : Finset I := {0,8,16}
local notation "N" => channels 16
local notation "F" => racahF 16
def dim := qdim 16 8

theorem dim_pos : 0 < dim := qdim_pos 16 _
theorem dim_ne : dim - 2 ≠ 0 := by
  have e : qNumber 16 9 = dim := qNumber_succ 16 (8 : I)
  exact e ▸ d_ne

private theorem last : qdim 16 16 = 1 := qdim_boson 4

private def power (x : I) : ℕ := if x=8 then 1 else 0

private theorem dim_power (x : I) (h : x ∈ support) : qdim 16 x = dim ^ power x := by
  simp only [support,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> norm_num [power,last,dim]

private theorem unit_compare :
    ∀ a ∈ support, ∀ b ∈ support, ∀ c ∈ support, ∀ d ∈ support, ∀ x ∈ support, ∀ y ∈ support,
      (a,b,c,d) ≠ (8,8,8,8) → (N).allows a b x → (N).allows x c d →
      (N).allows b c y → (N).allows a y d →
      ∃ r ∈ ({(0,0,0),(0,8,8),(8,0,8),(16,0,16),(8,8,8),(16,8,8)} : Finset (I × I × I)),
      (N).allows r.1 r.2.1 r.2.2 ∧ r.2.1 ∈ support ∧ r.2.2 ∈ support ∧
      power x + power y = power r.2.2 + power r.2.1 ∧
      profile a b c d x y = profile r.1 r.2.1 0 r.2.2 r.2.2 r.2.1 := by
  decide +kernel

theorem sparse_entry {a b c d x y : I}
    (ha : a ∈ support) (hb : b ∈ support) (hc : c ∈ support) (hd : d ∈ support)
    (hx : x ∈ support) (hy : y ∈ support) (ne : (a,b,c,d) ≠ (8,8,8,8))
    (h1 : (N).allows a b x) (h2 : (N).allows x c d)
    (h3 : (N).allows b c y) (h4 : (N).allows a y d) : F a b c d x y = 1 := by
  obtain ⟨⟨i,j,l⟩,_,hl,hj,hl',w,p⟩ := unit_compare a ha b hb c hc d hd x hx y hy ne h1 h2 h3 h4
  refine Eq.trans ?_ (racahF_right 16 i j l hl)
  rw [profile_entry 16 _ _ _ _ _ _ h1 h2 h3 h4,
    profile_entry 16 _ _ _ _ _ _ hl (by simp [allows_iff]) (by simp [allows_iff]) hl,
    dim_power x hx,dim_power y hy,dim_power l hl',dim_power j hj,← pow_add,← pow_add,w,p]

private theorem central_middle : F 8 8 8 8 8 8 = (((dim - 4) / (dim - 2) : ℝ) : ℂ) := by
  have e : qNumber 16 9 = dim := qNumber_succ 16 (8 : I)
  rw [profile_entry 16 _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
    show profile (k:=16) 8 8 8 8 8 8 = (0,[0,0,0,0],[4,4,4,4]) by decide +kernel,
    value,← sq,Real.sqrt_sq (qdim_pos 16 _).le]
  simp only [zpow_zero,one_mul]
  have v := central
  rw [e] at v
  exact congrArg Complex.ofReal v

private theorem contract_compare :
    ∀ x ∈ support, ∀ y ∈ support, (x,y) ≠ (8,8) →
      (N).allows 8 8 x ∧ (N).allows x 8 8 ∧ (N).allows 8 8 y ∧ (N).allows 8 y 8 ∧
      ∃ z ∈ support, (N).allows 8 8 z ∧ (N).allows z 8 8 ∧
        power x + power y = power z + power 0 ∧
        profile (k:=16) 8 8 8 8 x y = profile (k:=16) 8 8 8 8 z 0 := by
  decide +kernel

theorem central_entry (x y : I) (hx : x ∈ support) (hy : y ∈ support) :
    F 8 8 8 8 x y = ((if (x,y)=(8,8) then (dim-4)/(dim-2)
      else if x=8 ∨ y=8 then Real.sqrt dim / dim else 1/dim : ℝ) : ℂ) := by
  by_cases eq : (x,y) = (8,8)
  · simp only [Prod.mk.injEq] at eq
    rw [eq.1,eq.2,ite_eq_left rfl,central_middle]
  obtain ⟨h1,h2,h3,h4,z,hz,h5,h6,w,p⟩ := contract_compare x hx y hy eq
  have matchF : F 8 8 8 8 x y = F 8 8 8 8 z 0 := by
    rw [profile_entry 16 _ _ _ _ _ _ h1 h2 h3 h4,
      profile_entry 16 _ _ _ _ _ _ h5 h6 (by decide) (by decide),
      dim_power x hx,dim_power y hy,dim_power z hz,dim_power 0 (by decide),
      ← pow_add,← pow_add,w,p]
  rw [ite_eq_right eq,matchF,racahF_cap 16 _ _ _ h5,← sq,Real.sqrt_div (qdim_pos 16 z).le,
    Real.sqrt_sq (qdim_pos 16 _).le]
  have e : x=8 ∨ y=8 ↔ z=8 := by
    unfold power at w
    split_ifs at w <;> grind
  simp only [e]
  simp only [support,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> norm_num [last,dim]

end CatLib.SlTwo.SU2.E7
