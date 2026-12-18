/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:38:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairSquare
public import CatLib.FusionCategory.Frobenius.PairRange

/-! # The first possible dimension of a two-label graded obstruction -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C
local notation "F" => fusionBasedRingData (C := C) ℂ
local notation "T" => BasedRingData.upperCentralSeries (F)


theorem first_pair_data (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ A B g n d : ℕ, 0 < A ∧ 0 < B ∧ 0 < g ∧ A.Coprime B ∧ ¬ A^2 ∣ 4*g ∧
      1 < n ∧ n ∣ g ∧ A^2+B^2 ∣ g+g/n ∧ d^2 ∣ n ∧ A ≤ d*B ∧
      f x ^ 2 = (A^2*g : ℕ) ∧ f y ^ 2 = (B^2*g : ℕ) ∧ pairEigenvalue x y = ↑(B^2*g/n) ∧
      mass f (T 1) = (((A^2+B^2)*g : ℕ) : ℝ) := by
  have odd := odd_of_pair_failure s ne pair fail
  obtain ⟨X,px,ex⟩ := weak.simple_fpDim_sqrt ℂ x.rep
  obtain ⟨Y,py,ey⟩ := weak.simple_fpDim_sqrt ℂ y.rep
  have hx : f x ^ 2 = X := by rw [f,ex,Real.sq_sqrt (by positivity)]
  have hy : f y ^ 2 = Y := by rw [f,ey,Real.sq_sqrt (by positivity)]
  have m := odd_pair_mass two ne pair
  have M : mass f (T 1) = (X : ℝ)+Y := by rw [m,hx,hy]
  have part : partialDimension (T 1) x x = X := by
    have h := pair_partial ne pair
    rw [← m,mul_comm (mass f _),hx] at h
    exact mul_right_cancel₀ (show mass f (T 1) ≠ 0 by rw [M]; positivity) h
  obtain ⟨R,hr⟩ := weak_partial_nat weak 0 x y
  have sq := (mixing_bounds ne pair part M).2.2.2
  rw [hr] at sq
  obtain ⟨A,B,g,pa,pb,pg,cop,rfl,rfl⟩ := split_square (R := R) px py (by exact_mod_cast sq)
  have miss : ¬ A^2 ∣ 4*g := fun dv => fail (of_pair_cleared s two ne pair weak hx hy dv)
  have diff : f x ≠ f y := by
    intro eq
    rw [eq,hy] at hx
    have h : B^2*g = A^2*g := by exact_mod_cast hx
    have ab : A = B := by nlinarith [Nat.eq_of_mul_eq_mul_right pg h]
    subst B
    have one := cop.gcd_eq_one
    rw [Nat.gcd_self] at one
    exact miss (by simp [one])
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨n,mem,en,ev,_⟩ := pair_index_of_failure s two odd ne pair sd weak _ _ hx hy fail
  obtain ⟨dn,dv⟩ := index_divisors pg cop mem
  have hn := (mem_filter.mp mem).2.1
  obtain ⟨d,dd,le⟩ := link_square two ne pair odd diff weak (by omega : 0 < n) en
  have bound := pow_le_pow_left₀ (pos x).le ((div_le_iff₀ (pos y)).mp le) 2
  rw [mul_pow,hx,hy] at bound
  have nat : A^2*g ≤ d^2*(B^2*g) := by exact_mod_cast bound
  rw [← mul_assoc,← mul_pow] at nat
  have ab : A ≤ d*B :=
    (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (Nat.le_of_mul_le_mul_right nat pg)
  have size : mass f (T 1) = (((A^2+B^2)*g : ℕ) : ℝ) := by rw [add_mul,Nat.cast_add]; exact M
  exact ⟨A,B,g,n,d,pa,pb,pg,cop,miss,hn,dn,dv,dd,ab,hx,hy,ev,size⟩

theorem first_pair_cutoff (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    312 ≤ mass f (T 1) := by
  obtain ⟨A,B,g,n,d,pa,pb,pg,cop,miss,hn,dn,dv,dd,ab,_,_,_,size⟩ :=
    first_pair_data s two ne pair weak fail
  have lower := first_pair_bound s two ne pair weak fail
  rw [size] at lower ⊢
  exact_mod_cast pair_range pa pb pg cop miss hn dn dv dd ab (by exact_mod_cast lower)

end Perron
end CatLib.Frobenius.Tower
