/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:50:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwoPrimeCentralizer
public import CatLib.FusionCategory.SuperWitt.BurnsideTransfer
public import CatLib.FusionCategory.Symmetric.DeligneConsequences

/-! # Two-prime dimension when all invertibles are transparent

The nondegenerate case contradicts 9.15.7. A symmetric center of
dimension greater than two already contains a Tannakian subcategory.
In the remaining case of a transparent fermion we use the odd
simple outside the center from the proof of 9.15.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section Small
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]
    (integral : IsIntegralFusion (C := C) k)
    (transparent : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ∀ Y, Centralizes i.rep Y)
    (large : 2 < fusionGlobalFPDim (C := C) k)

include integral transparent large

private theorem SuperCenter.tannakian_of_transparent_invertibles (s : SuperCenter k C)
    {q a b : ℕ} (hq : q.Prime)
    (total : fusionGlobalFPDim (C := C) k = (2 ^ a * q ^ b : ℕ)) :
    HasNontrivialTannakianSubcategory k C := by
  let := SimpleClass.fintype k C
  obtain ⟨i,d,odd,dim,outside⟩ := s.exists_odd_simple_outside_center integral large
  obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow hq).mp
    ((odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
      (integral.simple_dimension_dvd_of_charZero total i dim))
  have ne : d ≠ 1 := fun h => outside (transparent i
    (tensorInvertible_of_fusionFPDim_sq k i (by rw [dim,h,Nat.cast_one,one_pow])))
  have pos : 0 < e := Nat.pos_of_ne_zero (fun h => ne (eq.trans (by rw [h,pow_zero])))
  have gt : 2 < q := by
    apply lt_of_le_of_ne hq.two_le
    intro h
    exact ne (Nat.eq_one_of_dvd_one (by
      subst q
      exact (odd.coprime_two_right.pow_right e).dvd_of_dvd_mul_left
        (by rw [mul_one]; exact eq.dvd)))
  exact s.exists_tannakian_of_prime_power_of_charZero integral hq gt pos i (eq ▸ dim)

/-- EGNO 9.15.9, applied inside the centralizer of the pointed part. -/
private theorem tannakian_of_two_prime_transparent_invertibles_small
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    HasNontrivialTannakianSubcategory k C := by
  let := SimpleClass.fintype k C
  let Z := centralizerClasses k (⊤ : ObjectProperty C)
  have nontriv : ClosedSimpleClasses.trivial k < Z := by
    apply lt_of_le_of_ne (ClosedSimpleClasses.trivial_le _)
    intro h
    have nd : IsMugerNondegenerate C := by
      rw [isMugerNondegenerate_iff_centralizer_top k,ClosedSimpleClasses.centralizer,
        ClosedSimpleClasses.property_top]
      exact h.symm
    have big : 1 < p ^ a * q ^ b := by
      rw [total] at large
      exact_mod_cast lt_trans (by norm_num : (1 : ℝ) < 2) large
    obtain ⟨i,nu,inv⟩ := exists_invertible_of_two_prime_dimension_of_charZero k nd integral hp hq big total
    exact nu ((isMugerNondegenerate_iff k).mp nd i fun j => transparent i inv _)
  have gt := ClosedSimpleClasses.strictMono_fpDim nontriv
  rw [ClosedSimpleClasses.fpDim_trivial] at gt
  obtain ⟨n,_,dim⟩ := (Z.integral_of_ambient integral).globalFPDim_nat
  change Z.fpDim = n at dim
  rw [dim] at gt
  have pos : 1 < n := by exact_mod_cast gt
  by_cases big : 2 < n
  · let := SymmetricFusionCategory.ofExisting k Z.Category
    have high : 2 < Z.fpDim := by rw [dim]; exact_mod_cast big
    have tan := exists_nontrivial_tannakian_of_symmetric_over k (C := Z.Category) high
    exact tan.map { F := Z.property.ι, ff := Z.property.fullyFaithfulι }
  have two : Z.fpDim = 2 := by rw [dim,show n = 2 by omega]; norm_num
  rcases slight_or_tannakian_of_center_two (k := k) (C := C) two with slight | tan
  · obtain ⟨s⟩ := (show Nonempty (SuperCenter k C) from slight)
    have dvd : 2 ∣ p ^ a * q ^ b := dvd_of_integral_natCast_div (K := ℝ) (by decide) (by
      simpa only [ClosedSimpleClasses.fpIndex,total,two,Nat.cast_ofNat] using Z.fpIndex_isIntegral)
    rcases Nat.prime_two.dvd_mul.mp dvd with d | d
    · have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp d
      subst p
      exact s.tannakian_of_transparent_invertibles integral transparent large hq total
    · have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hq d
      subst q
      rw [mul_comm] at total
      exact s.tannakian_of_transparent_invertibles integral transparent large hp total
  · exact tan

end Small

/-- The EGNO 9.15.9 reduction is independent of universe choices. The
common braided form preserves invertibility, centralization and dimension.
The Tannakian subcategory pulls back by positivity of the Drinfeld trace. -/
theorem tannakian_of_two_prime_transparent_invertibles
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (integral : IsIntegralFusion (C := C) k)
    (transparent : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ∀ Y, Centralizes i.rep Y)
    (large : 2 < fusionGlobalFPDim (C := C) k)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    HasNontrivialTannakianSubcategory k C := by
  obtain ⟨D,_,_,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  refine r.tannakian (tannakian_of_two_prime_transparent_invertibles_small (r.integral integral)
    ?_ (large.trans_eq r.globalFPDim) hp hq (r.globalFPDim.symm.trans total))
  intro j
  obtain ⟨i,rfl⟩ := r.labels.surjective j
  intro inv Y
  suffices braidedCentralizer (⊤ : ObjectProperty D) (r.labels i).rep from this Y trivial
  rw [transparent_iff_simple ℂ]
  intro t
  obtain ⟨v,rfl⟩ := r.labels.surjective t
  exact (r.centralizes i v).mp (transparent i ((r.invertible_iff i).mpr inv) _)

end CatLib
