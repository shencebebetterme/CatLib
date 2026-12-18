/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:37:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairExclude490
public import CatLib.FusionCategory.Frobenius.PairSquareGap
public import CatLib.FusionCategory.Frobenius.LinkIndicator

/-! # Two-label odd components below adjoint dimension 650 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
namespace Perron
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)

/-- The link and the indicator together force an extra factor of five
in the common dimension factor for this entire family. -/
theorem index_four_34 {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) {e : ℕ} (pe : 0 < e)
    (ex : f x = 6*Real.sqrt e) (ey : f y = 8*Real.sqrt e)
    (ev : pairEigenvalue x y = 16*(e : ℝ)) : 25 ∣ e := by
  have test := link_indicator two odd ne pair weak (A := 3) (B := 4) (d := 2)
    (by decide) (by decide) (by decide) pe (by decide)
    (by rw [ex]; norm_num) (by rw [ey]; norm_num)
    (by rw [ev,mul_pow,Real.sq_sqrt (by positivity)]; norm_num)
    2 125 (by decide) (by norm_num; exact link_34)
  norm_num at test
  omega

theorem of_first_pair_below_650 (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) (small : mass f (T 1) < 650) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,B,g,n,k,pa,pb,pg,cop,miss,hn,dn,dv,dk,ab,hx,hy,ev,size⟩ :=
    first_pair_data s two ne pair weak fail
  have odd := odd_of_pair_failure s ne pair fail
  have lower : 490 ≤ mass f (T 1) := le_of_not_gt fun h =>
    fail (of_small_first_pair s two ne pair weak h)
  rw [size] at lower small
  have diff : f x ≠ f y := by
    intro eq
    rw [eq,hy] at hx
    have h : B^2*g = A^2*g := by exact_mod_cast hx
    have same : A = B := by nlinarith [Nat.eq_of_mul_eq_mul_right pg h]
    subst B
    have one := cop.gcd_eq_one
    rw [Nat.gcd_self] at one
    exact miss (by simp [one])
  have en : f y ^ 2 / pairEigenvalue x y = n := by
    obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
    rw [div_eq_iff (eigenvalue_pos two odd ne pair sd).ne',ev,hy,← Nat.cast_mul,
      Nat.mul_div_cancel' (dn.trans (dvd_mul_left _ _))]
  obtain ⟨d,_,rfl⟩ := index_square two odd ne pair diff weak en
  have le : k ≤ d := (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    (Nat.le_of_dvd (by omega) dk)
  obtain ⟨rfl,cases⟩ := square_gap pa pb pg cop miss (ab.trans (Nat.mul_le_mul_right B le))
    hn dn dv (by exact_mod_cast lower) (by exact_mod_cast small)
  have px := pos x
  have py := pos y
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num at hx hy ev
    exact exclude490 two odd ne pair weak (by nlinarith) (by nlinarith) ev
  norm_num at hx hy ev
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have test := index_four_34 two odd ne pair weak (e := 5) (by decide)
    (by norm_num; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)])
    (by norm_num; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)])
    (by norm_num; exact ev)
  revert test
  decide

end Perron
end CatLib.Frobenius.Tower
