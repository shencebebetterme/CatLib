/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:50:22 +08:00
-/
module

public import CatLib.Models.IzumiXu.Category
public import CatLib.Models.TambaraYamagami.CategoricalDimension
public import CatLib.FusionCategory.FusionMultiplicity.Product

/-! # Cancelling the Izumi–Xu phase by a Tambara–Yamagami bicharacter -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Diagonal
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

abbrev Group := ZMod 3
abbrev TYLabel := TambaraYamagami.Label Group

theorem cube : omega ^ 3 = 1 := by
  linear_combination (omega-1) * omega_square

theorem pow_mod (n : ℕ) : omega ^ (n%3) = omega ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3,pow_add,pow_mul,cube,one_pow,mul_one]

def root : ℂˣ := Units.mk0 omega fun h => by simpa [h] using cube

def phaseChar (g : Group) := root ^ g.val

theorem char_add (g h : Group) : phaseChar (g+h) = phaseChar g * phaseChar h := by
  unfold phaseChar
  rw [ZMod.val_add,← pow_add]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]; exact pow_mod _)

theorem char_ne : phaseChar 1 ≠ 1 := by
  intro h
  have e : omega = 1 := by
    simpa [phaseChar,root,show (1:Group).val = 1 by decide] using congrArg Units.val h
  have w := omega_square
  rw [e] at w
  norm_num at w

def chi (g h : Group) := (phaseChar (g*h))⁻¹

def tau : ℂ := 1/(Real.sqrt 3:ℂ)

instance : TambaraYamagami.IsParameterPair chi tau where
  map_add_left a b c := by unfold chi; rw [add_mul,char_add]; simp [mul_comm]
  map_add_right a b c := by unfold chi; rw [mul_add,char_add]; simp [mul_comm]
  symm a b := by simp [chi,mul_comm]
  eq_zero_of_forall_eq_one a h := by
    by_contra n
    have e := h a⁻¹
    simp [chi,mul_inv_cancel₀ n,char_ne] at e
  card_mul_sq := by
    have e : (Real.sqrt 3:ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    norm_num [Group,ZMod.card,tau,div_pow,e]

open Coeff

def g (a : Group) : Label := ⟨a.val,lt_trans a.val_lt (by decide)⟩

theorem phase (a b : Group) :
    (recoupling .three).F (g a) 3 (g b) 3 (3,0,0) (3,0,0) = (phaseChar (a*b) : ℂ) := by
  change (channels .three).supported (F .three) _ _ _ _ _ _ = _
  unfold F
  rw [(evaluation .three).forward]
  have e : ∀ a b : Group, (channels .three).supported (symbols .three).numerator (g a) 3 (g b) 3 (3,0,0) (3,0,0) =
      rot (a*b).val scale := by decide +kernel
  rw [e,phaseChar,Units.val_pow_eq_pow_val]
  generalize a*b = x
  have h : x.val < 3 := x.val_lt
  interval_cases w : x.val <;> norm_num [rot,scale,Coeff.phase,value,Coeff.realPart,ground,root]
  linear_combination -omega_square

theorem cancel (a b : Group) :
    (recoupling .three).F (g a) 3 (g b) 3 (3,0,0) (3,0,0) * (chi a b : ℂ) = 1 := by
  rw [phase]
  exact Units.mul_inv (phaseChar (a*b))

end CatLib.IzumiXu.Diagonal
