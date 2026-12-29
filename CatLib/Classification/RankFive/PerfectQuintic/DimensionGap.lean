/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:04 +08:00
-/
module

public import CatLib.Classification.RankFive.SmallProducts

/-! # The dimension gap for a quintic fusion rule

A strengthening of the elementary small-dimension alternative used in
Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§§11 and 14.2 (pp. 20–21 and 28–29). With distinct dimensions and
self-duality the lower bound in the second alternative improves to
25. This will exclude large conductors by a second moment estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
set_option quotPrecheck false
local notation "d" => (fun i : SimpleClass C => fusionFPDim ℂ i.rep)
local notation "N" => categoryRule ℂ C
local notation "δ" => fusionDualClass (C := C) ℂ

namespace PerfectQuintic
open Finset SmallGenerator
local notation "L" => (categoryFusionSystem (C := C) ℂ)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

private theorem between {α : Type*} (s : Finset α) (f : α → ℕ) (v : α → ℝ)
    (a b : ℝ) (lo : ∀ i ∈ s, a ≤ v i) (hi : ∀ i ∈ s, v i ≤ b) (m : ℕ)
    (left : (m : ℝ) * b < ∑ i ∈ s, (f i : ℝ) * v i)
    (right : ∑ i ∈ s, (f i : ℝ) * v i < ((m : ℝ) + 1) * a)
    (pa : 0 < a) (pb : 0 < b) : False := by
  by_cases h : ∑ i ∈ s, f i ≤ m
  · apply left.not_ge
    calc
      _ ≤ ∑ i ∈ s, (f i : ℝ) * b :=
        sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hi i hi') (Nat.cast_nonneg _))
      _ = ((∑ i ∈ s, f i : ℕ) : ℝ) * b := by rw [Nat.cast_sum,sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) pb.le
  apply right.not_ge
  calc
    _ ≤ ((∑ i ∈ s, f i : ℕ) : ℝ) * a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h)) pa.le
    _ = ∑ i ∈ s, (f i : ℝ) * a := by rw [Nat.cast_sum,sum_mul]
    _ ≤ _ := sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (lo i hi') (Nat.cast_nonneg _))

private theorem square (sd : ∀ i : I, δ i = i)
    (t : ℝ) (pt : 2 < t) (lo : ∀ i : I, i ≠ o → t ≤ d i)
    (x : I) (nx : x ≠ o) (small : d x ^ 2 < 1 + 2*t) :
    ∃ y : I, y ≠ o ∧ N x x y = 1 ∧ d y = d x ^ 2 - 1 := by
  let s := univ.erase o
  have wt : ∑ i ∈ s, (N x x i : ℝ) * d i = d x ^ 2 - 1 := by
    have row := product x x
    rw [← add_sum_erase _ _ (mem_univ o),(L).dual_one,sd,dim_unit] at row
    unfold s
    rw [ite_eq_left rfl,Nat.cast_one,one_mul] at row
    nlinarith
  have lt : ((∑ i ∈ s, N x x i : ℕ) : ℝ) * t < 2 * t := by
    rw [Nat.cast_sum,sum_mul]
    refine lt_of_le_of_lt (sum_le_sum (g := fun i => (N x x i : ℝ) * d i)
      (fun i hi => mul_le_mul_of_nonneg_left (lo i (mem_erase.mp hi).1) (Nat.cast_nonneg _))) ?_
    rw [wt]
    linarith
  have bound : ∑ i ∈ s, N x x i < 2 := by exact_mod_cast lt_of_mul_lt_mul_right lt (by linarith : 0 ≤ t)
  have pos : 0 < ∑ i ∈ s, (N x x i : ℝ) * d i := by rw [wt];nlinarith [lo x nx]
  obtain ⟨y,hy,n⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have nz : N x x y ≠ 0 := by intro e; simp [e] at n
  rw [← add_sum_erase _ _ hy] at bound
  have one : N x x y = 1 := by omega
  have tail : ∑ i ∈ s.erase y, N x x i = 0 := by omega
  refine ⟨y,(mem_erase.mp hy).1,one,?_⟩
  rw [← wt,sum_eq_single_of_mem y hy,one,Nat.cast_one,one_mul]
  intro i hi ne
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp tail i
    (mem_erase.mpr ⟨ne,hi⟩)
  rw [h,Nat.cast_zero,zero_mul]

private theorem rest_bound
    (small : D ≤ 25) (s : Finset I) (part : s ⊆ univ.erase o)
    (a : ℝ) (low : ∀ i ∈ s, a ≤ d i ^ 2)
    (xs : Finset I) (dis : Disjoint xs s) (sub : xs ⊆ univ.erase o) :
    ∑ i ∈ xs, d i ^ 2 + s.card * a ≤ 24 := by
  have total : 1 + ∑ i ∈ univ.erase o, d i ^ 2 ≤ 25 := by
    have e : D = ∑ i, d i ^ 2 := by rw [fusionGlobalFPDim_eq_sum]
    rw [e,← add_sum_erase _ _ (mem_univ o),dim_unit,one_pow] at small
    exact small
  have lo := sum_le_sum (s := s) low
  rw [sum_const,nsmul_eq_mul] at lo
  have bound := sum_le_sum_of_subset_of_nonneg
    (union_subset sub part) (f := fun i => d i ^ 2) (fun i _ _ => sq_nonneg _)
  rw [sum_union dis] at bound
  linarith only [total,lo,bound]

variable (rank : Fintype.card (SimpleClass C) = 5) (small : fusionGlobalFPDim (C := C) ℂ ≤ 25)
include rank small

private theorem single_bound (t : ℝ) (pt : 2 < t)
    (lo : ∀ i : I, i ≠ o → t ≤ d i) (i : I) (ni : i ≠ o) :
    d i ^ 2 + 3*t ^ 2 ≤ 24 := by
  let s := (univ.erase o).erase i
  have mi := mem_erase.mpr ⟨ni,mem_univ i⟩
  have c : s.card = 3 := by
    unfold s
    rw [card_erase_of_mem mi,card_erase_of_mem (mem_univ _),card_univ,rank]
  have b := rest_bound small s (erase_subset _ _) (t ^ 2)
    (fun j hj => by nlinarith [lo j (mem_erase.mp (mem_erase.mp hj).2).1])
    {i} (by simp [s]) (by simpa using mi)
  simpa only [sum_singleton,c,Nat.cast_ofNat] using b

private theorem double_bound (i j : I) (ni : i ≠ o) (nj : j ≠ o) (ne : i ≠ j)
    (a : ℝ) (low : ∀ k : I, k ≠ o → k ≠ i → k ≠ j → a ≤ d k ^ 2) :
    d i ^ 2 + d j ^ 2 + 2*a ≤ 24 := by
  let s := ((univ.erase o).erase i).erase j
  have mi := mem_erase.mpr ⟨ni,mem_univ i⟩
  have mj := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨nj,mem_univ j⟩⟩
  have c : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem mj,card_erase_of_mem mi,card_erase_of_mem (mem_univ _),card_univ,rank]
  have b := rest_bound small s ((erase_subset _ _).trans (erase_subset _ _)) a
    (fun k hk => by simp [s] at hk; exact low k hk.2.2 hk.2.1 hk.1)
    {i,j} (by simp [disjoint_left,s]) (by intro k hk; simp at hk;rcases hk with rfl|rfl <;> simp_all)
  simpa only [sum_insert (by simp [ne] : i ∉ ({j} : Finset I)),sum_singleton,c,
    Nat.cast_ofNat] using b

private theorem small_minimum (sd : ∀ i : I, δ i = i)
    {x : I} (nx : x ≠ o) (pt : 2 < d x) (lo : ∀ i : I, i ≠ o → d x ≤ d i) :
    d x < 12/5 := by
  by_contra! large
  have hi (j : I) (nj : j ≠ o) : d j ≤ 13/5 := by
    nlinarith [single_bound rank small _ pt lo j nj]
  have many : ((univ.erase o).erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨nx,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,rank]
    decide
  obtain ⟨j,hj⟩ := many
  have nj := (mem_erase.mp (mem_erase.mp hj).2).1
  have jx := (mem_erase.mp hj).1
  have mass : d x * d j = ∑ i ∈ univ.erase o, (N x j i : ℝ) * d i := by
    rw [product,← add_sum_erase _ _ (mem_univ o),(L).dual_one,sd,
      ite_eq_right jx,Nat.cast_zero,zero_mul,zero_add]
  refine between (univ.erase o) (N x j) d (d x) (13/5)
    (fun i m => lo i (mem_erase.mp m).1) (fun i m => hi i (mem_erase.mp m).1)
    2 ?_ ?_ (dim_pos x) (by norm_num)
  · rw [← mass]
    norm_num
    nlinarith [lo j nj]
  · rw [← mass]
    norm_num
    nlinarith [hi j nj]

private theorem small_rule_impossible
    (inj : Function.Injective (d)) (sd : ∀ i : I, δ i = i)
    {x : I} (nx : x ≠ o) (pt : 2 < d x) (lo : ∀ i : I, i ≠ o → d x ≤ d i) : False := by
  have cap := small_minimum rank small sd nx pt lo
  obtain ⟨y,ny,fx,dy⟩ := square sd _ pt lo x nx (by nlinarith)
  have big : 3 < d y := by nlinarith
  have yx : y ≠ x := by intro e;rw [e] at big;linarith
  have unique (j : I) (nj : j ≠ o) (bj : 3 < d j) : y = j := by
    by_contra ne
    have t := double_bound rank small y j ny nj ne 4
      (fun i ni _ _ => by nlinarith [lo i ni])
    nlinarith
  have mid (j : I) (nj : j ≠ o) (jx : j ≠ x) : 5 ≤ d j ^ 2 := by
    by_contra! h
    obtain ⟨k,nk,_,dk⟩ := square sd _ pt lo j nj (by linarith)
    have bk : 3 < d k := by nlinarith [lo j nj]
    rw [← unique k nk bk,dy] at dk
    exact jx (inj (by nlinarith [dim_pos x,dim_pos j] : d j = d x))
  have near : d x < 51/25 := by
    have h := double_bound rank small x y nx ny yx.symm 5 (fun j nj jx _ => mid j nj jx)
    by_contra! l
    have max : 3.16 < d y := by nlinarith
    nlinarith
  have fx' : N x y x = 1 := by
    have h := (L).frobenius x x y
    rwa [sd,fx] at h
  let s := (univ.erase o).erase x
  have rest : d x * d y = d x + ∑ i ∈ s, (N x y i : ℝ) * d i := by
    unfold s
    rw [product,← add_sum_erase _ _ (mem_univ o),(L).dual_one,sd,
      ite_eq_right yx,Nat.cast_zero,zero_mul,zero_add,← add_sum_erase _ _ (mem_erase.mpr
      ⟨nx,mem_univ _⟩),fx',Nat.cast_one,one_mul]
  have upper (j : I) (nj : j ≠ o) : d j ≤ 4 := by
    nlinarith [single_bound rank small _ pt lo j nj]
  have lower (j : I) (nj : j ≠ o) (jx : j ≠ x) : 2.21 ≤ d j := by
    nlinarith [mid j nj jx,dim_pos j]
  refine between s (N x y) d 2.21 4
    (fun i m => lower i (mem_erase.mp (mem_erase.mp m).2).1 (mem_erase.mp m).1)
    (fun i m => upper i (mem_erase.mp (mem_erase.mp m).2).1)
    1 ?_ ?_ (by norm_num) (by norm_num)
  · rw [Nat.cast_one]
    nlinarith
  · have ymax : d y ≤ 3.162 := by nlinarith
    rw [Nat.cast_one]
    nlinarith

omit small in
/-- Distinct nonunit dimensions above two in rank five force global
dimension greater than 25. -/
theorem twenty_five (inj : Function.Injective (d)) (large : ∀ i : I, i ≠ o → 2 < d i) :
    25 < D := by
  by_contra! small
  have sd (i : I) : δ i = i := inj (dim_dual i)
  have h : (univ.erase o).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,rank]
    decide
  obtain ⟨x,hx,lo⟩ := exists_min_image (univ.erase o) d h
  have nx := (mem_erase.mp hx).1
  exact small_rule_impossible rank small inj sd nx (large x nx)
    (fun i ni => lo i (mem_erase.mpr ⟨ni,mem_univ _⟩))

end PerfectQuintic
end CatLib.RankFive
