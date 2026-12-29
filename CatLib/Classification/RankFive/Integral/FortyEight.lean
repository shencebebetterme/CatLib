/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.CentralRows
public import CatLib.Classification.RankFive.Integral.TwistBound

/-! # Excluding the dimension-48 rule

Following the twist-moment obstruction in S. Palcoux, *Grothendieck
rings of complex fusion categories: rank 5*, §8.2, use the integral
characters of codegrees four and sixteen. Symmetry between just these
rows forces the diagonal in the first row to be integral. This bypasses
the need to determine the other two non-Perron rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 4096

private def a : Fin 5 → ℤ := ![1,1,1,-1,0]
private def b : Fin 5 → ℤ := ![1,1,1,3,-2]

private theorem a_mul : ∀ i j, a i * a j =
    ∑ k, (Residual.dim48.record.rule i j k : ℤ) * a k := by decide +kernel

private theorem b_mul : ∀ i j, b i * b j =
    ∑ k, (Residual.dim48.record.rule i j k : ℤ) * b k := by decide +kernel

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "L" => SimpleClass (Center C)

theorem Witness.not_dim48 (w : Witness C .dim48) : False := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C w.weakly_integral
  let r := ribbonCenterOfSpherical ℂ p hs
  let S := centerNormalizedS p r
  let u : L := fusionUnitClass ℂ
  let n (x : L) (i) := coeff x (w.e i)
  obtain ⟨A,_,_,a0,dA,sa⟩ := w.integral_row p hs a (by decide) a_mul
    (f := 4) (by decide +kernel) (by decide)
  obtain ⟨B,vB,tB,_,dB,sb⟩ := w.integral_row p hs b (by decide) b_mul
    (f := 16) (by decide +kernel) (by decide)
  change S u A = 1 / (↑(4:ℕ) : ℂ) at a0
  change ∀ j, S A j = ↑(∑ i, (n j i : ℤ) * a i) / (↑(4:ℕ) : ℂ) at sa
  change ∀ j, S B j = ↑(∑ i, (n j i : ℤ) * b i) / (↑(16:ℕ) : ℂ) at sb
  change (∑ i, n A i * ![1,1,1,3,6] i) * 4 = 48 at dA
  change (∑ i, n B i * ![1,1,1,3,6] i) * 16 = 48 at dB
  simp [Fin.sum_univ_succ] at dA dB
  have one : n B 0 = 1 := by unfold n; rw [w.unit]; exact vB
  have sym (i j) : S i j = S j i := by
    unfold S centerNormalizedS
    simp only [Matrix.of_apply]
    rw [r.sMatrix_comm ℂ i j]
  have off : S A B = 3 / 4 := by
    have h : ∑ i, (n B i : ℤ) * a i = 3 := by
      simp [a,Fin.sum_univ_succ]
      omega
    rw [sa,h]
    norm_num
  have back : ∑ i, (n A i : ℤ) * b i = 12 := by
    have h := off
    rw [sym,sb] at h
    have eq : ((↑(∑ i, (n A i : ℤ) * b i) : ℂ)) = 12 := by
      norm_num at h ⊢
      linear_combination 16*h
    exact_mod_cast eq
  have diag : ∃ m : ℤ, S A A = m := by
    have congr : ∑ i, (n A i : ℤ) * a i = 4 * (3 - (n A 3 : ℤ)) := by
      simp [a,b,Fin.sum_univ_succ] at back ⊢
      omega
    refine ⟨3-(n A 3 : ℤ),?_⟩
    rw [sa,congr]
    push_cast
    ring
  have on : S A u = 1 / 4 := by rw [sym,a0]; norm_num
  have ne : u ≠ B := by intro e; rw [e,off] at on; norm_num at on
  have au : A ≠ u := by
    obtain ⟨m,hm⟩ := diag
    intro e
    rw [← e,hm] at on
    have bad : m * 4 = (1 : ℤ) := by
      exact_mod_cast (eq_div_iff (by norm_num : (4:ℂ) ≠ 0)).mp on
    omega
  have tu : twistScalar ℂ r u = 1 := by
    simpa only [u,vacuum_unit,Nat.cast_one,mul_one] using
      twist_fixed p r (centerBraidingTwist_induced p) u
  have test := twist_one_pair_bound S (twistScalar ℂ r) sym
    (centerNormalizedS_unitary p hs r (centerBraidingTwist_induced p))
    (ribbonTwist_norm_one r)
    (centerNormalizedS_twistRelation p hs r (centerBraidingTwist_induced p))
    A u B ne au diag (by rw [on]; norm_num) tu tB
    (by rw [on,map_div₀,map_one,map_ofNat]) (by rw [off,map_div₀,map_ofNat,map_ofNat])
  rw [on,off] at test
  norm_num [norm_div] at test

end CatLib.RankFive.Integral
