/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:39:14 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenMass
public import CatLib.FusionCategory.FibonacciAction

/-! # Detecting a simple of golden dimension in a short quadratic row -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))

local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 5
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

open scoped goldenRatio

theorem trace_cost {x y : ℝ} (c : IntegerCoordinates 5 (x:ℂ) (y:ℂ)) (lower : 1 ≤ x)
    (upper : y^2 < 4) (small : c.coeff^2 ≤ 6) (ne : x ≠ φ) :
    4 + 5*c.coeff^2 ≤ c.trace^2 + 20*(c.coeff^2 / 4) := by
  obtain ⟨a,b,s,dif,par⟩ := c
  change b^2 ≤ 6 at small
  change 4 + 5*b^2 ≤ a^2 + 20*(b^2 / 4)
  have tr : (a:ℝ) = x+y := by exact_mod_cast s
  have sub : x-y = (b:ℝ)*R := by exact_mod_cast dif
  have lo : 2 < R := by nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hi : R < 5/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have lb : 0 ≤ b := by
    by_contra! h
    have v' : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    have : y < 2 := by nlinarith
    nlinarith
  have ub : b ≤ 2 := by nlinarith
  norm_num at par
  interval_cases b <;> norm_num at par sub ⊢
  · have : 2 ≤ a := by exact_mod_cast (show 2 ≤ (a:ℝ) by linarith)
    nlinarith
  · have : -1 < a := by exact_mod_cast (show -1 < (a:ℝ) by linarith)
    have ha : a ≠ 1 := by
      intro h
      rw [h,Int.cast_one] at tr
      exact ne (by unfold Real.goldenRatio;linarith)
    have : 3 ≤ a := by omega
    nlinarith
  · have : 0 < a := by exact_mod_cast (show 0 < (a:ℝ) by nlinarith)
    have : 2 ≤ a := by omega
    nlinarith

theorem golden_entry (τ : ℂ ≃+* ℂ) (move : τ F ≠ F)
    (coord : ∀ i : L, Nonempty (IntegerCoordinates 5 (v i) (τ (v i))))
    {n : ℤ} (mass : (n:ℂ) = F + τ F) (sm : (n:ℝ) - D < 4)
    (rank : n ≤ 15 ∨ n ≤ 30 ∧ 6 ≤ Fintype.card L) :
    ∃ i : L, fusionFPDim ℂ i.rep = φ := by
  let c (i : L) := (coord i).some
  have ne : τ.toRingHom.comp f ≠ f := fun e => move
    ((fp_degree τ).symm.trans ((congrArg dualCodegree e).trans (fp_degree (RingEquiv.refl ℂ))))
  have orth : ∑ i, v i * τ (v i) = 0 := by
    have z := cross_character (τ.toRingHom.comp f) f
    rw [ite_eq_right ne] at z
    simpa [mul_comm] using z
  have sum : ∑ i, v i^2 = F := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
    simp
  have sum' : ∑ i, τ (v i)^2 = τ F := by rw [← sum,map_sum];simp
  obtain ⟨asq,bsq⟩ := golden_moments v (fun i => τ (v i)) c orth (n := n)
    (by rw [sum,sum'];exact mass)
  let y (i : L) := ((c i).trace:ℝ) - fusionFPDim ℂ i.rep
  have yi (i : L) : (y i:ℂ) = τ (v i) := by
    unfold y
    rw [Complex.ofReal_sub,Complex.ofReal_intCast,(c i).sum]
    ring
  have ym : ∑ i, y i^2 = (n:ℝ)-D := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,yi,sum',Complex.ofReal_sub,
      Complex.ofReal_intCast,mass,add_sub_cancel_left]
  by_contra! no
  have cost (i) : 4 + 5*(c i).coeff^2 ≤ (c i).trace^2 + 20*((c i).coeff^2 / 4) := by
    have hi := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    have hb := Finset.single_le_sum (fun j _ => sq_nonneg (c j).coeff) (Finset.mem_univ i)
    rw [ym] at hi
    let ci : IntegerCoordinates 5 (v i) (y i:ℂ) := ⟨(c i).trace,(c i).coeff,
      by rw [yi,(c i).sum],by rw [yi,(c i).difference],(c i).parity⟩
    have cost := trace_cost ci
      (one_le_fusionFPDim_of_nonzero ℂ i.rep (fun z => id_nonzero _ (z.eq_of_src _ _)))
      (hi.trans_lt sm)
    dsimp only [ci] at cost
    exact cost (by omega) (no i)
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => cost i
  have cut := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (show 4*((c i).coeff^2/4) ≤ (c i).coeff^2 by omega)
  rw [← Finset.mul_sum] at cut
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,asq,bsq] at all
  have pos := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨fusionUnitClass ℂ⟩)
  omega

end CatLib.SmallGlobal
