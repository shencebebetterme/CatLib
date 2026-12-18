/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:23:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairTwists

/-! # Odd central rows and the complementary character

Projecting the two induction columns onto the complementary character
gives two real moment identities. The signs force two distinct families
of rows. Within each family the rows come in opposite-twist pairs.
-/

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
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
open CharacterProjector IntrinsicSphericalization
namespace Perron
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C

private theorem two_signs {ι : Type*} [Fintype ι] (r l : ι → ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (w : ι → ℝ)
    (val : ∀ i, w i = a*r i - b*l i)
    (left : ∑ i, w i * r i = 2*(a^2+b^2)*a)
    (right : ∑ i, w i * l i = -(2*(a^2+b^2)*b))
    (pair : ∀ i, w i ≠ 0 → ∃ j, i ≠ j ∧ w j = w i) :
    ∃ i, 0 < w i ∧ w i < a^2+b^2 := by
  have pos : ∃ i, 0 < w i := by
    by_contra! h
    have le : ∑ i, w i * r i ≤ 0 :=
      sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (Nat.cast_nonneg _)
    rw [left] at le
    exact le.not_gt (by positivity)
  have neg : ∃ i, w i < 0 := by
    by_contra! h
    have le : 0 ≤ ∑ i, w i * l i :=
      sum_nonneg fun i _ => mul_nonneg (h i) (Nat.cast_nonneg _)
    rw [right] at le
    exact le.not_gt (by exact neg_neg_of_pos (by positivity))
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,hj,eq⟩ := pair i hi.ne'
  obtain ⟨k,hk⟩ := neg
  have total : ∑ z, w z ^ 2 = 2*(a^2+b^2)^2 := by
    have e (z) : w z ^ 2 = a * (w z * r z) - b * (w z * l z) := by rw [val]; ring
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,left,right]
    ring
  have bound : ∑ z ∈ ({i,j} : Finset ι), w z ^ 2 < ∑ z, w z ^ 2 := by
    have hki : k ≠ i := fun e => hk.not_ge (e.symm ▸ hi.le)
    have hkj : k ≠ j := fun e => hk.not_ge (by rw [e,eq]; exact hi.le)
    have sub : ({i,j} : Finset ι) ⊆ univ.erase k := by
      intro z hz
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rcases mem_insert.mp hz with rfl | h
      · exact hki.symm
      exact (mem_singleton.mp h).trans_ne hkj.symm
    have le := sum_le_sum_of_subset_of_nonneg sub (f := fun z => w z ^ 2)
      (fun z _ _ => sq_nonneg _)
    rw [← add_sum_erase _ _ (mem_univ k)]
    exact le.trans_lt (lt_add_of_pos_left _ (sq_pos_of_ne_zero hk.ne))
  rw [sum_pair hj,eq,total] at bound
  exact ⟨i,hi,by nlinarith [sq_nonneg a,sq_nonneg b]⟩

theorem odd_row_support {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (pair : piece C 1 x = {x,y})
    (p : PivotalStructure C) (hs : p.IsSpherical) (j : J)
    (hit : B x j ≠ 0 ∨ B y j ≠ 0) :
    (∀ i, i ≠ x → i ≠ y → B i j = 0) ∧
    ∃ k : J, j ≠ k ∧ ∀ i, B i k = B i j := by
  obtain ⟨i,oi,hi⟩ : ∃ i : I, (γ).degree i ≠ 1 ∧ B i j ≠ 0 := by
    rcases hit with hx | hy
    · exact ⟨x,odd,hx⟩
    exact ⟨y,(odd_support two odd pair y).mpr (.inr rfl),hy⟩
  obtain ⟨support,k,same,tw⟩ := paired_row p hs i oi two j hi
  refine ⟨fun m mx my => ?_,k,?_,same⟩
  · by_contra h
    exact ((odd_support two odd pair m).mp (support m h)).elim mx my
  rintro rfl
  have nz := (twistScalar_isOfFinOrder ℂ (ribbonCenterOfSpherical ℂ p hs) j
    (Vafa.simpleTwist_isOfFinOrder ℂ _ j)).isUnit.ne_zero
  exact nz (by linear_combination tw / 2)

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
theorem odd_row_sum {x y : I} (ne : x ≠ y) (j : J)
    (supp : ∀ i, i ≠ x → i ≠ y → B i j = 0) (v : I → ℂ) :
    ∑ i, (B i j : ℂ) * v i = B x j * v x + B y j * v y := by
  rw [← add_sum_erase _ _ (mem_univ x),
    sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  intro i hi e
  simp [supp i (mem_erase.mp hi).1 e]

theorem character_column (χ : GrothendieckRing C →+* ℂ) (i : I) :
    ∑ j : J, χ (GrothendieckRing.of j.rep.1) * (B i j : ℂ) =
      dualCodegree χ * χ (GrothendieckRing.of i.rep) := by
  have nz : dualCodegree χ ≠ 0 := fun z => (InducedUnit.dualCodegree_positive χ).ne' (congrArg Complex.re z)
  rw [← character_mass i χ,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  field_simp

theorem deviation_columns {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℝ}
    (ha : 0 < a) (ea : pairEigenvalue x y = a^2) (eb : f x / f y * a = b) :
    (∑ j : J, (a*B x j - b*B y j) * B x j = 2*(a^2+b^2)*a) ∧
    (∑ j : J, (a*B x j - b*B y j) * B y j = -(2*(a^2+b^2)*b)) := by
  obtain ⟨χ,hx,hy,code⟩ := pair_character two odd ne pair sd
  rw [ea,Real.sqrt_sq ha.le] at hx hy
  rw [neg_mul,eb] at hy
  rw [ea,show 2 * (1 + (f x / f y)^2) * a^2 = 2 * (a^2+b^2) by rw [← eb]; ring] at code
  let w (j : J) := a*B x j - b*B y j
  have hit (j : J) (h : w j ≠ 0) : B x j ≠ 0 ∨ B y j ≠ 0 := by
    by_contra! e
    exact h (by simp [w,e])
  have col (i : I) (e : i = x ∨ i = y) :
      ((∑ j : J, w j * B i j : ℝ) : ℂ) = dualCodegree χ * χ (GrothendieckRing.of i.rep) := by
    rw [Complex.ofReal_sum,← character_column]
    refine sum_congr rfl fun j _ => ?_
    by_cases z : B i j = 0
    · simp [z]
    have touches : B x j ≠ 0 ∨ B y j ≠ 0 := e.elim (fun h => .inl (h ▸ z)) (fun h => .inr (h ▸ z))
    have supp := (odd_row_support two odd pair p hs j touches).1
    have h : χ (GrothendieckRing.of j.rep.1) =
        ∑ k : I, (B k j : ℂ) * χ (GrothendieckRing.of k.rep) := by
      rw [GrothendieckRing.of_eq_sum_simples ℂ,map_sum]
      refine sum_congr rfl fun k _ => ?_
      simp [zsmul_eq_mul]
      exact .inl rfl
    rw [h,odd_row_sum ne j supp (fun k => χ (GrothendieckRing.of k.rep)),hx,hy]
    simp only [w,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_neg]
    ring
  constructor
  · apply Complex.ofReal_injective
    rw [col x (.inl rfl),code,hx,← Complex.ofReal_mul]
  · apply Complex.ofReal_injective
    rw [col y (.inr rfl),code,hy,← Complex.ofReal_mul,mul_neg]

theorem deviation_norm {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℝ}
    (ha : 0 < a) (ea : pairEigenvalue x y = a^2) (eb : f x / f y * a = b) :
    ∑ j : J, (a*B x j - b*B y j)^2 = 2*(a^2+b^2)^2 := by
  obtain ⟨left,right⟩ := deviation_columns two odd ne pair sd p hs ha ea eb
  have eq (j : J) : (a*B x j - b*B y j)^2 =
      a*((a*B x j - b*B y j)*B x j) - b*((a*B x j - b*B y j)*B y j) := by ring
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,left,right]
  ring

/-- A positive deviation row strictly below the half-codegree bound. -/
theorem positive_deviation {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ea : pairEigenvalue x y = a^2) (eb : f x / f y * a = b) :
    ∃ j : J, 0 < a*B x j - b*B y j ∧ a*B x j - b*B y j < a^2+b^2 := by
  let w (j : J) := a*B x j - b*B y j
  have hit (j : J) (h : w j ≠ 0) : B x j ≠ 0 ∨ B y j ≠ 0 := by
    by_contra! e
    exact h (by simp [w,e])
  obtain ⟨left,right⟩ := deviation_columns two odd ne pair sd p hs ha ea eb
  apply two_signs (B x) (B y) ha hb w (fun _ => rfl) left right
  intro i hi
  obtain ⟨j,hj,same⟩ := (odd_row_support two odd pair p hs i (hit i hi)).2
  exact ⟨j,hj,by simp only [w,same]⟩

end Perron
end CatLib.Frobenius.Tower
