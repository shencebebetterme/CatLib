/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:20:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedEscape

/-! # Perron bounds on all mixed constituents of a two-label orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

namespace Perron

private theorem reduced {n : ℕ} {x y : I}
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) (ne : x ≠ y)
    (pair : piece C (n+1) x = {x,y}) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ f x * b = f y * a := by
  obtain ⟨z,hz,mix⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
  obtain ⟨t,dim⟩ := weak_stage_nat weak hz
  let m := fusionMultiplicity ℂ z.rep x.rep y.rep
  let r := fusionMultiplicity ℂ z.rep x.rep x.rep
  have mp : 0 < m := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp mix : N z x y ≠ 0))
  have eq := pair_row x y ne pair z hz
  rw [dim] at eq
  change (t : ℝ) * f x = r * f x + m * f y at eq
  have h : r < t := by
    have e : (r : ℝ) < t := (mul_lt_mul_iff_left₀ (pos x)).mp
      (by rw [eq]; exact lt_add_of_pos_right _ (mul_pos (by positivity) (pos y)))
    exact_mod_cast e
  obtain ⟨a,b,cop,ha,hb⟩ := Nat.exists_coprime m (t-r)
  have hg := Nat.gcd_pos_of_pos_left (t-r) mp
  refine ⟨a,b,Nat.pos_of_mul_pos_right (ha ▸ mp : 0 < a * m.gcd (t-r)),
    Nat.pos_of_mul_pos_right (by rw [← hb]; omega : 0 < b * m.gcd (t-r)),cop,?_⟩
  apply mul_right_cancel₀ (show (m.gcd (t-r) : ℝ) ≠ 0 by positivity)
  rw [mul_assoc,mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← hb,← ha,Nat.cast_sub h.le]
  linear_combination eq

/-- The compressed block satisfies the same quadratic identity as a stage actor. -/
theorem ambient_equation {n : ℕ} {x y : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (z : I) :
    N x z y * (f x ^ 2 - f y ^ 2) = (N x z x - N y z y) * (f x * f y) := by
  obtain ⟨a,ha,mix⟩ := (show y ∈ piece C n x by rw [pair]; simp)
  have rev : piece C n y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C n x from ⟨a,ha,mix⟩),pair,Set.pair_comm]
  have r := pair_row x y ne pair a ha
  have t := pair_row y x ne.symm rev (δ a) ((closed_stage (B) n).dual ha)
  rw [f_dual,dual,dual] at t
  have e := PairBlock.right_relation N (fun i j t => (occurs i j t).mpr)
    assoc ne pair ha z
  apply mul_left_cancel₀ ((occurs ..).mp mix)
  linear_combination N x z y * (f y * r - f x * t) + f x * f y * e

private theorem block_gap {p q m a b : ℕ} (_pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (pm : 0 < m)
    (rel : m*a^2 + q*(a*b) = m*b^2 + p*(a*b)) :
    a^2 * a + q * a ≤ p * a + m * b := by
  have da : a ∣ m := (cop.pow_right 2).dvd_of_dvd_mul_right (by
    apply (Nat.dvd_add_iff_left (show a ∣ p*(a*b) from dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mpr
    rw [← rel]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
  have db : b ∣ m := (cop.symm.pow_right 2).dvd_of_dvd_mul_right (by
    apply (Nat.dvd_add_iff_left (show b ∣ q*(a*b) from dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mpr
    rw [rel]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  apply Nat.le_of_mul_le_mul_right _ pb
  calc
    _ = a*b*a^2 + q*(a*b) := by ring
    _ ≤ m*a^2 + q*(a*b) := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd pm (cop.mul_dvd_of_dvd_of_dvd da db))) _
    _ = _ := by rw [rel]; ring

private theorem ambient_gap {x y : I} {a b : ℕ} (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (e : f x * b = f y * a) {n : ℕ} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) {z : I} (hit : (B).Occurs x z y) :
    ((a : ℝ)^2 + N y z y) * f x ≤ N x z x * f x + N x z y * f y := by
  have rel : N x z y * (a : ℝ)^2 + N y z y * (a*b : ℝ) =
      N x z y * (b : ℝ)^2 + N x z x * (a*b : ℝ) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (pos x).ne')
    linear_combination (a : ℝ)^2 * ambient_equation ne pair z +
      (-N x z y * (f x * b + f y * a) + (N y z y - N x z x) * a * f x) * e
  let m (i j : I) := fusionMultiplicity ℂ i.rep z.rep j.rep
  have pm : 0 < m x y := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp hit : N x z y ≠ 0))
  have h := block_gap (p := m x x) (q := m y y) pa pb cop pm (by
    unfold N at rel
    unfold m
    exact_mod_cast rel)
  have hr : (a : ℝ)^2 * a + N y z y * a ≤ N x z x * a + N x z y * b := by
    unfold N
    unfold m at h
    exact_mod_cast h
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < a by positivity)).mp
  have hx := pos x
  linear_combination f x * hr + N x z y * e

private theorem large_numerator (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {x y : I} {a b : ℕ} (pa : 0 < a) (e : f x * b = f y * a) {n : ℕ} (ne : x ≠ y)
    (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) : 3 ≤ a := by
  by_contra! low
  have dv : a ∣ 2 := by interval_cases a <;> decide
  obtain ⟨c,hc⟩ := dv
  have er : (Nat.card (fusionUniversalGradingGroup ℂ C) : ℝ) * (f y / f x) = (b*c : ℝ) := by
    rw [two,hc,Nat.cast_mul,← mul_div_assoc,div_eq_iff (pos x).ne']
    linear_combination -(c : ℝ)*e
  have ec := congrArg Complex.ofReal er
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,f] at ec
  apply fail
  apply of_graded_ratio s ne pair
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have pu := pseudoUnitary_of_weaklyIntegral weak
  rw [mul_pow,div_pow,← norm_eq C s,← norm_eq C s,squaredNorm_eq_fpDim_sq pu,
    squaredNorm_eq_fpDim_sq pu,← div_pow,← mul_pow,ec]
  exact ((isIntegral_natCast b).mul (isIntegral_natCast c)).pow 2

/-- Every constituent of x* y satisfies the gap bound, with strict
inequality when the right action on x leaves the pair. -/
theorem ambient_bound (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {x y z : I} {n : ℕ} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (hit : (B).Occurs x z y) :
    9 + N y z y ≤ f z ∧
    ((∃ i ∉ piece C (n+1) x, (B).Occurs x z i) → 9 + N y z y < f z) := by
  obtain ⟨a,b,pa,pb,cop,e⟩ := reduced weak ne pair
  have high : (3 : ℝ) ≤ a := by exact_mod_cast large_numerator weak s two pa e ne pair fail
  have le := (mul_le_mul_of_nonneg_right
    (add_le_add_left (show (9 : ℝ) ≤ (a : ℝ)^2 by nlinarith) (N y z y)) (pos x).le).trans
      (ambient_gap pa pb cop e ne pair hit)
  let S := (univ.erase x).erase y
  have r : f z * f x = N x z x * f x + N x z y * f y + ∑ i ∈ S, N x z i * f i := by
    rw [mul_comm,← row,← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ y⟩),← add_assoc]
  have nn (i : I) (_ : i ∈ S) : 0 ≤ N x z i * f i := mul_nonneg (nonneg ..) (pos i).le
  constructor
  · apply (mul_le_mul_iff_left₀ (pos x)).mp
    rw [r]
    exact le.trans (le_add_of_nonneg_right (sum_nonneg nn))
  rintro ⟨i,off,occ⟩
  apply (mul_lt_mul_iff_left₀ (pos x)).mp
  rw [r]
  apply le.trans_lt
  apply lt_add_of_pos_right
  have hi : i ∈ S := by simpa [S,pair,and_comm] using off
  exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (nonneg ..) ((occurs ..).mp occ).symm)
    (pos i)) (single_le_sum nn hi)

/-- A deep pair forces an ambient mixed constituent of dimension
at least ten outside the preceding stage. -/
theorem deep_large (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {n : ℕ} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y}) (deep : piece C 1 x ≠ {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ z ∉ T n, (B).Occurs y x z ∧ 10 ≤ f z ∧ ∃ j ∉ piece C (n+1) x, (B).Occurs z x j := by
  obtain ⟨V,_,l,h⟩ := cross_of_failure s x gen sd two fail
  have dx : δ x = x := by
    let := simple_rightDual ℂ x.rep
    simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨sd.symm⟩
  obtain ⟨z,zo,hit,_,i,off,esc⟩ := h.deep_mixing dx pair deep
  refine ⟨z,zo,hit,?_,i,off,esc⟩
  have zy := ((B).occurs_right_dual z x y).mpr (by change (B).Occurs y (δ x) z; rwa [dx])
  have rev (j : I) (hj : (B).Occurs z x j) : (B).Occurs x (δ z) (δ j) := by
    have v := ((B).occurs_dual ..).mpr hj
    change (B).Occurs (δ x) (δ z) (δ j) at v
    rwa [dx] at v
  have dy := h.dual n y pair
  have mix := rev y zy
  rw [dy] at mix
  have high := (ambient_bound weak s two ne pair fail mix).2
    ⟨δ i,fun e => off ((dual_stable_pair pair dx dy i).mp e),rev i esc⟩
  rw [f_dual] at high
  have mem : z ∈ T 1 := by
    have hy : y ∈ piece C 1 x := by
      have sub (m : ℕ) : T (m+1) ⊆ T 1 := by
        induction m with
        | zero => exact Set.Subset.refl _
        | succ m ih => exact fun _ hm => ih (ad_le (B) (closed_stage (B) _) hm)
      obtain ⟨a,ha,e⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
      exact ⟨a,sub n ha,e⟩
    obtain ⟨a,ha,e⟩ := hy
    obtain ⟨t,ht,tz⟩ := ((B).occurs_assoc a x x z).mp ⟨y,e,hit⟩
    exact (closed_stage (B) 1).mul ha (BasedRingData.Generated.of_mem
      ⟨x,Set.mem_univ _,by change (B).Occurs x (δ x) t; rwa [dx]⟩) tz
  obtain ⟨t,eq⟩ := weak_stage_nat weak (n := 0) mem
  have gt : (9 : ℝ) < t := by rw [← eq]; exact (le_add_of_nonneg_right (nonneg ..)).trans_lt high
  rw [eq]
  exact_mod_cast (show 10 ≤ t from (show 9 < t by exact_mod_cast gt))

end Perron
end CatLib.Frobenius.Tower
