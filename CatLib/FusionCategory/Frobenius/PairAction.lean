/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:56:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedPair
public import CatLib.FusionRing.BasedRingTrace

/-! # The complementary line of a two-object odd component

The functional with values 1 and −FPdim(x)/FPdim(y) kills the regular
odd vector. The even action on this quotient is the same on the two
sides, by self-duality of x and the dimension equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

open SelfDualSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C

theorem right_col (a j : I) : ∑ i, N i a j * f i = f a * f j := by
  have rot (i : I) : N i a j = N (fusionDualClass ℂ j) i (fusionDualClass ℂ a) := by
    have e (l m n : I) : (B).coeff l m n = (fusionMultiplicity ℂ l.rep m.rep n.rep : ℤ) :=
      fusionClassBasis_mul_coeff ℂ l m n
    have eq := (B).coeff_rotate i a j
    rw [e,e] at eq
    unfold N
    exact_mod_cast eq
  simp_rw [rot]
  rw [col,f_dual,f_dual,mul_comm]

def oddRow (x y i : I) : ℝ := if i = x then 1 else if i = y then -(f x / f y) else 0

def evenRow (x y i : I) : ℝ := N i x x - f x / f y * N i x y

theorem odd_sum (x y : I) (ne : x ≠ y) (h : I → ℝ) :
    ∑ k, h k * oddRow x y k = h x - f x / f y * h y := by
  rw [← add_sum_erase _ _ (mem_univ x),
    sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  · simp [oddRow,ne.symm]; ring
  intro j hj e
  simp [oddRow,(mem_erase.mp hj).1,e]

theorem odd_support {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (pair : piece C 1 x = {x,y}) (i : I) :
    (γ).degree i ≠ 1 ↔ i = x ∨ i = y := by
  have mem : i ∈ piece C 1 x ↔ i = x ∨ i = y := by rw [pair]; rfl
  rw [← mem,first_piece]
  exact ⟨fun h => ((Nat.card_eq_two_iff' 1).mp two).unique h odd,
    fun e => (show (γ).degree i = (γ).degree x from e) ▸ odd⟩

private theorem supported_pair {x y : SimpleClass C} (ne : x ≠ y) (h : I → ℝ)
    (supp : ∀ j, j ≠ x → j ≠ y → h j = 0) : ∑ j, h j = h x + h y := by
  rw [← add_sum_erase _ _ (mem_univ x),
    sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  exact fun j hj e => supp j (mem_erase.mp hj).1 e

theorem odd_product {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (i j : I) :
    ∑ k, N i j k * oddRow x y k =
      evenRow x y i * oddRow x y j + oddRow x y i * evenRow x y j := by
  let E (a : I) := (γ).degree a = 1
  have support := odd_support two odd pair
  have oy : ¬ E y := (support y).mpr (.inr rfl)
  have zero {a b c : I} (e : E a ↔ E b) (oc : ¬ E c) : N a b c = 0 := by
    by_contra nz
    apply oc
    unfold E
    rw [(γ).mul_degree a b c ((occurs ..).mpr nz)]
    by_cases h : E a
    · rw [show (γ).degree a = 1 from h,show (γ).degree b = 1 from e.mp h,one_mul]
    have eq := ((Nat.card_eq_two_iff' 1).mp two).unique h (inv_ne_one.mpr (mt e.mpr h))
    rw [eq,inv_mul_cancel]
  have off {a : I} (ha : E a) : a ≠ x ∧ a ≠ y :=
    not_or.mp (mt (support a).mpr (not_not.mpr ha))
  have fo {a : I} (ha : E a) : oddRow x y a = 0 := by
    simp [oddRow,(off ha).1,(off ha).2]
  have ge {a : I} (ha : ¬ E a) : evenRow x y a = 0 := by
    have e : E a ↔ E x := iff_of_false ha odd
    simp [evenRow,zero e odd,zero e oy]
  let F (a b : I) := N a b x - f x / f y * N a b y
  have vanish {a b : I} (e : E a ↔ E b) : F a b = 0 := by
    simp [F,zero e odd,zero e oy]
  have lin (h : I → ℝ) (supp : ∀ k, E k → h k = 0) (eq : ∑ k, h k * f k = 0) (k : I) :
      h k = h x * oddRow x y k := by
    by_cases hk : E k
    · rw [supp k hk,fo hk,mul_zero]
    rw [supported_pair ne _ (fun l lx ly => by
      rw [supp l (by by_contra hl; exact (support l).mp hl |>.elim lx ly),zero_mul])] at eq
    rcases (support k).mp hk with rfl | rfl
    · simp [oddRow]
    · simp only [oddRow,ite_eq_right ne.symm,ite_true]
      have nz := (pos k).ne'
      field_simp
      linarith
  rw [odd_sum _ _ ne]
  change F i j = _
  by_cases hi : E i
  · rw [fo hi,zero_mul,add_zero]
    apply lin (F i) (fun k hk => vanish (iff_of_true hi hk))
    simp only [F,sub_mul,mul_assoc, sum_sub_distrib,← mul_sum,col]
    have nz := (pos y).ne'
    field_simp
    ring
  by_cases hj : E j
  · have swap : N j x x = N x j x := by
      unfold N
      rw [fusionMultiplicity_swap_outer _ _ _ sd,fusionMultiplicity_swap_last x.rep j.rep x.rep sd]
    have xy : N j x y = N x j y := by
      have split (a b : I) (deg : (γ).degree a * (γ).degree b = (γ).degree x) :
          N a b x * f x + N a b y * f y = f a * f b := by
        rw [← row]
        symm
        apply supported_pair ne (fun k => N a b k * f k)
        intro k kx ky
        suffices N a b k = 0 by simp [this]
        by_contra h
        exact ((support k).mp (by rw [(γ).mul_degree a b k ((occurs ..).mpr h),deg]; exact odd)).elim kx ky
      have e := split j x (by rw [show (γ).degree j = 1 from hj,one_mul])
      rw [swap,mul_comm (f j),← split x j (by rw [show (γ).degree j = 1 from hj,mul_one])] at e
      exact mul_right_cancel₀ (pos y).ne' (add_left_cancel e)
    rw [fo hj,mul_zero,zero_add,mul_comm (oddRow ..),evenRow,swap,xy]
    apply lin (fun k => F k j) (fun k hk => vanish (iff_of_true hk hj))
    simp only [F,sub_mul,mul_assoc, sum_sub_distrib,← mul_sum,right_col]
    have nz := (pos y).ne'
    field_simp
    ring
  rw [vanish (iff_of_false hi hj),ge hi,ge hj,zero_mul,mul_zero,add_zero]

end Perron
end CatLib.Frobenius.Tower
