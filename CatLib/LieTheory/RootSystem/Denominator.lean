/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:51:50 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.InversionLength
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The Weyl denominator identity

Expand the Weyl product as a signed sum over subsets of positive roots.
Simple reflections negate the coefficient of each reflected weight.
The only strictly dominant weight with a nonzero coefficient is `ρ`,
so the expansion is exactly the alternating sum over its Weyl orbit.
This proves the denominator formula even for test functions other than
exponentials.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.WeylDenominator
open RootPairing WeylWord Finset
open scoped Classical

variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    [P.IsCrystallographic] [P.IsReduced]

local notation "ρ" => weylVector P b

/-- The positive roots indexed by the original root system. -/
def positives := univ.filter b.IsPos

/-- The exponent of a summand, obtained by subtracting the selected roots. -/
def exponent (s : Finset ι) : M := ρ - ∑ i ∈ s, P.root i

/-- Signed expansion of the Weyl denominator tested against `f`. -/
def expansion (f : M → ℂ) : ℂ :=
  ∑ s ∈ (positives b).powerset, (-1) ^ s.card * f (exponent b s)

omit [P.IsCrystallographic] [P.IsReduced] in
private theorem split (f : M → ℂ) {j : ι} (hj : j ∈ b.support) :
    expansion b f = ∑ s ∈ ((positives b).erase j).powerset,
      (-1) ^ s.card * (f (exponent b s) - f (exponent b s - P.root j)) := by
  have hm : j ∈ positives b := mem_filter.mpr ⟨mem_univ _, b.isPos_of_mem_support hj⟩
  unfold expansion
  rw [← insert_erase hm, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, insert_erase hm]
  apply sum_congr rfl
  intro s hs
  have hn : j ∉ s := fun h => notMem_erase _ _ (mem_powerset.mp hs h)
  rw [card_insert_of_notMem hn, pow_succ,
    show exponent b (insert j s) = exponent b s - P.root j by
      unfold exponent
      rw [sum_insert hn]
      abel]
  ring

/-- A simple reflection interchanges the two terms for each subset of
the remaining positive roots. -/
theorem reflect (f : M → ℂ) {j : ι} (hj : j ∈ b.support) :
    expansion b (fun x => f (P.reflection j x)) = -expansion b f := by
  let := P.indexNeg
  let p := P.reflectionPerm j
  let R := (positives b).erase j
  have stable (s : Finset ι) (hs : s ∈ R.powerset) : s.image p ∈ R.powerset := by
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨hne,hpos⟩ : k ≠ j ∧ b.IsPos k := by
      simpa [R, positives] using (mem_powerset.mp hs hk)
    have hne' : p k ≠ j := by
      intro heq
      have ht : k = P.reflectionPerm j j := by simpa [p] using congrArg p heq
      exact (Base.IsPos.neg_iff_not b j).mp (show b.IsPos (P.reflectionPerm j j) from ht ▸ hpos) (b.isPos_of_mem_support hj)
    exact mem_erase.mpr ⟨hne',mem_filter.mpr ⟨mem_univ _,hpos.reflectionPerm hj hne⟩⟩
  have inv (s : Finset ι) (_ : s ∈ R.powerset) : (s.image p).image p = s := by
    rw [image_image, show (p ∘ p) = id from funext (fun i => by simp [p]), image_id]
  rw [split b _ hj, split b f hj, ← sum_neg_distrib]
  refine sum_bij' (fun s _ => s.image p) (fun s _ => s.image p) stable stable inv inv ?_
  intro s _
  have he : P.reflection j (exponent b s) = exponent b (s.image p) - P.root j := by
    unfold exponent
    rw [map_sub, map_sum, sum_image p.injective.injOn, P.reflection_apply j ρ,
      coroot_weylVector P b hj, one_smul]
    simp only [p, P.root_reflectionPerm]
    abel
  rw [map_sub, he, P.reflection_apply_self, sub_neg_eq_add, sub_add_cancel,
    card_image_of_injective s p.injective]
  ring

/-- The coefficient at `x` in the signed subset expansion. -/
def coeff (x : M) : ℂ := expansion b fun y => if y = x then 1 else 0

theorem coeff_reflection {j : ι} (hj : j ∈ b.support) (x : M) :
    coeff b (P.reflection j x) = -coeff b x := by
  have h := reflect b (fun y => if y = x then 1 else 0) hj
  have e (y : M) : P.reflection j y = x ↔ y = P.reflection j x := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp_rw [e] at h
  exact h

variable (ε : P.weylGroup →* ℂ) (hs : ∀ j ∈ b.support, ε (weylGroup.ofIdx P j) = -1)
include hs in
theorem coeff_smul (w : P.weylGroup) (x : M) : coeff b (w • x) = ε w * coeff b x := by
  obtain ⟨l,rfl⟩ := exists_word b w
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [eval_cons, mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      coeff_reflection b j.property, ih, map_mul, hs _ j.property, neg_one_mul, neg_mul]

private theorem pair_positive {s : Finset ι} (hs : s ⊆ positives b) (hne : s.Nonempty) :
    0 < (P.posRootForm ℝ).form ρ (∑ i ∈ s, P.root i) := by
  rw [map_sum]
  exact sum_pos (fun i hi => (sign_pair (P := P) ρ i).1.mpr
    (rho_pos b (mem_filter.mp (hs hi)).2)) hne

private theorem exponent_eq_rho {s : Finset ι} (hs : s ⊆ positives b)
    (h : ∀ j ∈ b.support, 0 < P.coroot' j (exponent b s)) : exponent b s = ρ := by
  let B := P.posRootForm ℝ
  let y := exponent b s - ρ
  have hn (j) (hj : j ∈ b.support) : 0 ≤ P.coroot' j y := by
    have hj' := h j hj
    have eq : P.coroot' j (exponent b s) =
        1 - ((∑ i ∈ s, P.pairingIn ℤ i j : ℤ) : ℝ) := by
      rw [exponent, map_sub, map_sum, coroot_weylVector P b hj]
      simp [← P.algebraMap_pairingIn ℤ]
    rw [eq] at hj'
    unfold y
    rw [map_sub,eq,coroot_weylVector P b hj]
    have hi : (∑ i ∈ s, P.pairingIn ℤ i j) < 1 := by exact_mod_cast sub_pos.mp hj'
    have ht : ((∑ i ∈ s, P.pairingIn ℤ i j : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast Int.le_of_lt_add_one (by simpa using hi)
    linarith
  have hρ : 0 ≤ B.form y ρ := by
    rw [weylVector, map_smul, map_sum, smul_eq_mul]
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun i hi => (sign_pair (P := P) y i).2.mpr
      (nonneg_of_dominant b hn (mem_filter.mp hi).2)
  by_cases he : s = ∅
  · simp [he, exponent]
  have hn' := pair_positive b hs (nonempty_iff_ne_empty.mpr he)
  rw [(LinearMap.BilinForm.isSymm_iff.mpr B.symm).eq, show y = -(∑ i ∈ s, P.root i) by unfold y exponent; abel, map_neg,
    neg_nonneg] at hρ
  exact (not_lt_of_ge hρ hn').elim

theorem coeff_rho : coeff b ρ = 1 := by
  unfold coeff expansion
  rw [sum_eq_single ∅]
  · simp [exponent]
  · intro s hs hne
    have hn : exponent b s ≠ ρ := by
      intro h
      have hp := pair_positive b (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hne)
      rw [sub_eq_self.mp h,map_zero] at hp
      exact lt_irrefl _ hp
    simp [hn]
  · simp

omit [P.IsCrystallographic] [P.IsReduced] in
private theorem support {x : M} (h : coeff b x ≠ 0) :
    ∃ s ∈ (positives b).powerset, exponent b s = x := by
  by_contra! ht
  exact h (sum_eq_zero fun s hs => by simp [ht s hs])

variable [P.IsRootSystem]
include hs in
theorem orbit_of_coeff_ne_zero {x : M} (hx : coeff b x ≠ 0) :
    ∃ w : P.weylGroup, w • ρ = x := by
  obtain ⟨w,hw⟩ := exists_weylGroup_weak_sign P x ρ
  have hn : coeff b (w • x) ≠ 0 := by
    rw [coeff_smul b ε hs]
    exact mul_ne_zero ((Group.isUnit w).map ε).ne_zero hx
  obtain ⟨s,hs',he⟩ := support b hn
  have h (j) (hj : j ∈ b.support) : 0 < P.coroot' j (w • x) := by
    have hl : 0 ≤ P.coroot' j (w • x) := by simpa [coroot_weylVector P b hj] using hw j
    refine lt_of_le_of_ne hl fun hz => ?_
    have hc := coeff_reflection b hj (w • x)
    rw [P.reflection_apply, ← hz, zero_smul, sub_zero] at hc
    exact hn (by linear_combination hc / 2)
  have e : w • x = ρ := by
    rw [← he]
    apply exponent_eq_rho b (mem_powerset.mp hs')
    rw [he]
    exact h
  exact ⟨w⁻¹, by rw [← e, inv_smul_smul]⟩

omit [P.IsRootSystem] in
/-- The Weyl group acts freely at `ρ`. -/
theorem orbit_injective : Function.Injective (fun w : P.weylGroup => w • ρ) := by
  intro u v h
  apply inv_mul_eq_one.mp
  have e : (u⁻¹ * v) • ρ = ρ := by
    change u • ρ = v • ρ at h
    rw [mul_smul, ← h, inv_smul_smul]
  apply eq_one b
  intro i hi
  rw [(rho_sign b _).1]
  have he := (u⁻¹ * v).val.coroot'_weightEquiv i ρ
  change P.coroot' (P.weylGroupToPerm (u⁻¹ * v) i) ((u⁻¹ * v) • ρ) = _ at he
  rw [e] at he
  rw [he]
  exact rho_pos b hi

variable [Fintype P.weylGroup]
include hs in
/-- The Weyl denominator formula tested against an arbitrary function. -/
theorem identity (f : M → ℂ) :
    (∑ w : P.weylGroup, ε w * f (w • ρ)) = expansion b f := by
  let S := (positives b).powerset
  let O := univ.image (fun w : P.weylGroup => w • ρ)
  let T := S.image (exponent b)
  have sub : O ⊆ T := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr (support b (by
      rw [coeff_smul b ε hs, coeff_rho, mul_one]
      exact ((Group.isUnit w).map ε).ne_zero))
  calc
    _ = ∑ x ∈ O, coeff b x * f x := by
      unfold O
      rw [sum_image (orbit_injective b).injOn]
      simp_rw [coeff_smul b ε hs, coeff_rho, mul_one]
    _ = ∑ x ∈ T, coeff b x * f x := by
      apply sum_subset sub
      intro x _ hx
      have hz : coeff b x = 0 := by
        by_contra h
        obtain ⟨w,hw⟩ := orbit_of_coeff_ne_zero b ε hs h
        exact hx (mem_image.mpr ⟨w,mem_univ _,hw⟩)
      rw [hz, zero_mul]
    _ = expansion b f := by
      unfold coeff expansion
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs'
      have hm : exponent b s ∈ T := mem_image_of_mem _ hs'
      rw [sum_eq_single_of_mem _ hm]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]

include hs in
/-- Exponential form of the denominator formula, with `u` the
real evaluation functional and `z` a complex parameter. -/
theorem exponential (u : M →ₗ[ℝ] ℝ) (z : ℂ) :
    (∑ w : P.weylGroup, ε w * Complex.exp (2 * u (w • ρ) * z)) =
      ∏ i ∈ positives b,
        (Complex.exp (u (P.root i) * z) - Complex.exp (-(u (P.root i) * z))) := by
  rw [identity b ε hs (fun x => Complex.exp (2 * u x * z)), expansion, prod_sub]
  apply sum_congr rfl
  intro s hs'
  have hsum := sum_sdiff (f := P.root) (mem_powerset.mp hs')
  rw [mul_assoc ((-1 : ℂ) ^ s.card), ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 2
  rw [sum_neg_distrib, ← sum_mul, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← map_sum u, ← map_sum u]
  change 2 * (↑(u ((2 : ℝ)⁻¹ • (∑ i ∈ positives b, P.root i) - ∑ i ∈ s, P.root i)) : ℂ)
    * z = _
  rw [← hsum, map_sub, map_smul, map_add, smul_eq_mul]
  push_cast
  ring

end CatLib.LieTheory.WeylDenominator
