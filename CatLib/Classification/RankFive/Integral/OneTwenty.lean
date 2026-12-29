/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:43:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.CentralRows
public import CatLib.Classification.RankFive.Integral.TwistBound
public import CatLib.Classification.RankFive.Integral.UnrestrictedSieve

/-! # Obstruction at global dimension 120

The two integral rows have codegrees five and eight. As in S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*, §8.2, p. 16,
look at their common normalized S-entry. Here the dimension of the
restriction and its vacuum multiplicity already force that entry to
be a nonzero integer. Unitarity excludes it without determining the
restrictions of the two nonreal rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

private def five : Fin 5 → ℤ := ![1,1,1,1,-1]
private def eight : Fin 5 → ℤ := ![1,1,1,-2,1]

private theorem five_mul : ∀ i j, five i * five j =
    ∑ k, (Extra.dim120.record.rule i j k : ℤ) * five k := by decide +kernel

private theorem eight_mul : ∀ i j, eight i * eight j =
    ∑ k, (Extra.dim120.record.rule i j k : ℤ) * eight k := by decide +kernel

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local notation "L" => SimpleClass (Center C)

theorem Numbered.not_dim120 (w : Numbered C Extra.dim120.record) : False := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C w.weakly_integral
  let r := ribbonCenterOfSpherical ℂ p hs
  let S := centerNormalizedS p r
  let u : L := fusionUnitClass ℂ
  obtain ⟨A,_,_,a0,_,sa⟩ := w.integral_row p hs five (by decide) five_mul
    (f := 5) (by decide +kernel) (by decide)
  obtain ⟨B,vB,_,_,dB,_⟩ := w.integral_row p hs eight (by decide) eight_mul
    (f := 8) (by decide +kernel) (by decide)
  let n (i : Fin 5) := coeff B (w.e i)
  change (∑ i, n i * ![1,1,1,6,9] i) * 8 = 120 at dB
  simp [Fin.sum_univ_succ] at dB
  have one : n 0 = 1 := by unfold n; rw [w.unit]; exact vB
  let m : ℤ := 3 - n 3 - 2 * (n 4 : ℤ)
  have positive : 0 < m := by unfold m; omega
  have off : S A B = (m : ℂ) := by
    have val : ∑ i, (n i : ℤ) * five i = m * 5 := by
      simp [five,Fin.sum_univ_succ,m]
      omega
    have saB := sa B
    change S A B = (↑(∑ i, (n i : ℤ) * five i) : ℂ) / (↑(5:ℕ) : ℂ) at saB
    rw [saB,val]
    push_cast
    ring
  have sym (i j) : S i j = S j i := by
    unfold S centerNormalizedS
    simp only [Matrix.of_apply]
    rw [r.sMatrix_comm ℂ i j]
  change S u A = 1 / (↑(5:ℕ) : ℂ) at a0
  have on : S A u = 1 / 5 := by rw [sym,a0]; norm_num
  have ne : B ≠ u := by
    intro eq
    have h := off
    rw [eq,on] at h
    have impossible : m * 5 = (1 : ℤ) := by
      exact_mod_cast (eq_div_iff (by norm_num : (5:ℂ) ≠ 0)).mp h.symm
    omega
  have mass := square_mass S sym
    (centerNormalizedS_unitary p hs r (centerBraidingTwist_induced p)) A
  have zero := integral_entry_eq_zero (S A) mass ne ⟨m,off⟩ (by rw [on]; norm_num)
  exact (Int.cast_ne_zero.mpr positive.ne') (off.symm.trans zero)

end CatLib.RankFive.Integral
