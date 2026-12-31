/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:11:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitDivisibility
public import CatLib.FusionCategory.Frobenius.ArcNumerators

/-! # Scaling a monic equation over a principal open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {R L : Type} [CommRing R] [Field L] [Algebra R L]

theorem scale (P : L[X]) (mon : P.Monic) (x : L) (root : P.eval x = 0) (D : R)
    (clear : ∀ j, ∃ m : ℕ, P.coeff j * algebraMap R L D ^ m ∈ (algebraMap R L).range) :
    ∃ m : ℕ, IsIntegral R (algebraMap R L D ^ m * x) := by
  choose d hd using clear
  let m := (Finset.range P.natDegree).sup d
  let i := algebraMap R L
  have l : P.scaleRoots (i D ^ m) ∈ Polynomial.lifts i := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_scaleRoots,← pow_mul]
    rcases lt_trichotomy j P.natDegree with h|rfl|h
    · have le : d j ≤ m := Finset.le_sup (f := d) (Finset.mem_range.mpr h)
      have e := le.trans (Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt h))
      rw [← Nat.add_sub_of_le e,pow_add,← mul_assoc]
      exact i.range.mul_mem (hd j) (i.range.pow_mem (RingHom.mem_range_self _ _) _)
    · rw [Nat.sub_self,mul_zero,pow_zero,mul_one,mon.coeff_natDegree]
      exact ⟨1,map_one i⟩
    rw [coeff_eq_zero_of_natDegree_lt h,zero_mul]
    exact ⟨0,map_zero i⟩
  obtain ⟨Q,eq,_,mQ⟩ := lifts_and_natDegree_eq_and_monic l ((monic_scaleRoots_iff _).mpr mon)
  refine ⟨m,Q,mQ,?_⟩
  rw [← eval_map,show Q.map (algebraMap R L) = _ from eq]
  exact scaleRoots_eval₂_eq_zero (RingHom.id L) root

variable {J k : Type} [Field k] {D b : MvPolynomial J k}
local notation "R₀" => MvPolynomial J k
local notation "L₀" => Sep R₀
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀

open MulAction

theorem product_clears {s : S₀} [Fintype (orbit (Deck R₀) s)] (nz : b ≠ 0)
    (h : ∀ j, ∃ (m : ℕ) (a : R₀), inc (b ^ Nat.card (orbit (Deck R₀) s)) * inc a =
      inc D ^ m * (product (orbit (Deck R₀) s) (inc b)).coeff j) :
    Clears inc D b s := by
  let O := orbit (Deck R₀) s
  let i := algebraMap R₀ L₀
  let f := (LiftRing R₀).val.toRingHom
  have nz' : i b ≠ 0 := fun e => nz ((map_eq_zero_iff _ (lift_injective R₀)).mp (Subtype.ext e))
  let z (a : O) := f a.val / i b
  let P := ∏ a : O, (X - C (z a))
  have eq : (product O (inc b)).map f = C (i b ^ Nat.card O) * P := by
    have u := product_map O (inc b) f (RingHom.id L₀) z (fun a => (mul_div_cancel₀ _ nz').symm)
    rwa [Polynomial.map_id] at u
  have mon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have root : P.eval (s.val / i b) = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨s,mem_orbit_self s⟩ : O)) (by
      rw [eval_sub,eval_X,eval_C]; exact sub_self _)
  have m (j) : ∃ m : ℕ, P.coeff j * i D ^ m ∈ i.range := by
    obtain ⟨m,a,u⟩ := h j
    have k := congrArg f u
    rw [map_mul f,map_pow inc,map_pow f,map_mul f,map_pow f,← coeff_map,eq,coeff_C_mul] at k
    refine ⟨m,?_⟩
    change i b ^ Nat.card O * i a = i D ^ m * (i b ^ Nat.card O * P.coeff j) at k
    rw [mul_left_comm (i D ^ m),mul_comm (i D ^ m)] at k
    have q := mul_left_cancel₀ (pow_ne_zero _ nz') k
    exact ⟨a,q⟩
  obtain ⟨d,ad⟩ := scale P mon _ root D m
  refine ⟨d,⟨_,ad⟩,Subtype.ext ?_⟩
  change i b * (i D ^ d * (s.val / i b)) = i D ^ d * s.val
  rw [mul_left_comm,mul_div_cancel₀ _ nz']

end CatLib.Frobenius.External.Companion.Affine.Jets
