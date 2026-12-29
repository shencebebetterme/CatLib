/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Sieve
public import CatLib.Classification.RankFive.Integral.TwistBound
public import CatLib.FusionCategory.Center.IntegralRows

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

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass (Center C)

theorem Witness.not_dim48 (w : Witness C .dim48) : False := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  have total : fusionGlobalFPDim (C := C) ℂ = 48 := by
    have h : fusionGlobalFPDim (C := C) ℂ = ((48 : ℕ) : ℝ) := w.total
    simpa using h
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨48,by simpa using total⟩
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C weak
  let r := ribbonCenterOfSpherical ℂ p hs
  let S := centerNormalizedS p r
  let u : L := fusionUnitClass ℂ
  let n (x : L) (i) := coeff x (w.e i)
  have unit : w.e.symm (fusionUnitClass ℂ) = 0 := by rw [← w.unit,w.e.symm_apply_apply]
  obtain ⟨A,_,_,a0,dA,sa⟩ := exists_integral_row p hs weak w.e a
    (by rw [unit]; decide) (by rw [w.rule]; exact a_mul)
    (f := 4) (by decide +kernel) (by decide)
  obtain ⟨B,vB,tB,_,dB,sb⟩ := exists_integral_row p hs weak w.e b
    (by rw [unit]; decide) (by rw [w.rule]; exact b_mul)
    (f := 16) (by decide +kernel) (by decide)
  change S u A = 1 / (↑(4:ℕ) : ℂ) at a0
  change ∀ j, S A j = ↑(∑ i, (n j i : ℤ) * a i) / (↑(4:ℕ) : ℂ) at sa
  change ∀ j, S B j = ↑(∑ i, (n j i : ℤ) * b i) / (↑(16:ℕ) : ℂ) at sb
  have mass (j : L) : fusionFPDim ℂ j.rep.1 =
      ((n j 0 + n j 1 + n j 2 + 3*n j 3 + 6*n j 4 : ℕ) : ℝ) := by
    rw [fusionFPDim_sum_simples ℂ,← w.e.sum_comp]
    have dim (i : Fin 5) : fusionFPDim ℂ (w.e i).rep =
        ((![1,1,1,3,6] i : ℕ) : ℝ) := w.dims i
    simp [dim,Fin.sum_univ_succ,n,coeff]
    ring
  have hA : n A 0 + n A 1 + n A 2 + 3*n A 3 + 6*n A 4 = 12 := by
    rw [mass,total] at dA
    norm_num at dA
    exact_mod_cast dA
  have hB : n B 0 + n B 1 + n B 2 + 3*n B 3 + 6*n B 4 = 3 := by
    rw [mass,total] at dB
    norm_num at dB
    exact_mod_cast dB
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
