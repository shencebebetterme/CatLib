/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:57:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairAction
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # Characters of a binary grading with two odd simples

Associativity determines the even part of the product from its odd part.
The two rows then combine into a real character for either choice of
square root of the second eigenvalue of multiplication by x².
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
local notation "d" => IntrinsicSphericalization.simpleDimension C

open SelfDualSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C

def pairEigenvalue (x y : I) := ∑ k, N x x k * evenRow x y k

theorem even_unit {x y : I} (ne : x ≠ y) (sd : x.rep ≅ x.repᘁ) : evenRow x y (fusionUnitClass ℂ) = 1 := by
  have dx : fusionDualClass ℂ x = x := by
    let := simple_rightDual ℂ x.rep
    simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨sd.symm⟩
  have eq (i : I) : N (fusionUnitClass ℂ) x i = if i = x then 1 else 0 := by
    rw [N,fusionMultiplicity_swap_outer _ _ _ sd]
    have e := fusionMultiplicity_unit ℂ i x
    rw [dx] at e
    split_ifs at * <;> exact_mod_cast e
  simp [evenRow,eq,ne.symm]

theorem even_odd_zero {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ) : evenRow x y x = 0 := by
  have eq := odd_product two odd ne pair sd x x
  rw [odd_sum _ _ ne,show oddRow x y x = 1 by simp [oddRow]] at eq
  unfold evenRow at *
  linarith

theorem even_product {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (i j : I) : ∑ k, N i j k * evenRow x y k =
    evenRow x y i * evenRow x y j + oddRow x y i * oddRow x y j * pairEigenvalue x y := by
  let G (a b : I) := ∑ k, N a b k * evenRow x y k
  have cross (a b : I) : G a b = evenRow x y a * evenRow x y b + oddRow x y a * G b x := by
    calc
      _ = ∑ k, N b x k * (∑ l, N a k l * oddRow x y l) := by
        simp_rw [odd_sum _ _ ne]
        simp only [G,evenRow,mul_sub,sum_sub_distrib,mul_left_comm _ (f x / f y),
          ← mul_sum,assoc]
      _ = _ := by
        rw [sum_congr rfl (fun k (_ : k ∈ (univ : Finset I)) =>
          congrArg (N b x k * ·) (odd_product two odd ne pair sd a k))]
        rw [show evenRow x y b = ∑ k, N b x k * oddRow x y k from (odd_sum _ _ ne _).symm]
        simp only [G,mul_add,sum_add_distrib,mul_left_comm _ (evenRow x y a),
          mul_left_comm _ (oddRow x y a),mul_sum]
  have z := even_odd_zero two odd ne pair sd
  change G i j = _
  rw [cross i j,cross j x,z,mul_zero,zero_add,mul_assoc (oddRow x y i)]
  rfl

theorem even_mass {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ) : ∑ k, evenRow x y k ^ 2 =
    (1 + (f x / f y)^2) * pairEigenvalue x y := by
  have split (k : I) : evenRow x y k = N x x k - f x / f y * N y x k := by
    rw [evenRow,N,N,N,N,fusionMultiplicity_swap_outer k.rep _ _ sd,
      fusionMultiplicity_swap_outer k.rep _ _ sd]
  have e (k : I) : evenRow x y k ^ 2 = N x x k * evenRow x y k -
      f x / f y * (N y x k * evenRow x y k) := by
    rw [sq,← mul_assoc,← sub_mul,← split]
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,even_product two odd ne pair sd y x]
  have z := even_odd_zero two odd ne pair sd
  rw [z]
  unfold pairEigenvalue
  simp [oddRow,ne.symm]
  ring

theorem eigenvalue_pos {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ) : 0 < pairEigenvalue x y := by
  have h : 0 < ∑ k, evenRow x y k ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨fusionUnitClass ℂ,mem_univ _,by rw [even_unit ne sd]; norm_num⟩
  rw [even_mass two odd ne pair sd] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem even_at_y {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (pair : piece C 1 x = {x,y}) :
    evenRow x y y = 0 := by
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have eq := ((Nat.card_eq_two_iff' 1).mp two).unique oy (inv_ne_one.mpr odd)
  have z (i : I) (hi : (γ).degree i ≠ 1) : N y x i = 0 := by
    by_contra nz
    apply hi
    rw [(γ).mul_degree y x i ((occurs ..).mpr nz),eq,inv_mul_cancel]
  simp [evenRow,z x odd,z y oy]

/-- The character whose positive value at x is the square root of
the complementary eigenvalue, together with its formal codegree. -/
theorem pair_character {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ) :
    ∃ χ : GrothendieckRing C →+* ℂ,
      χ (GrothendieckRing.of x.rep) = (Real.sqrt (pairEigenvalue x y) : ℂ) ∧
      χ (GrothendieckRing.of y.rep) = (-(f x / f y) * Real.sqrt (pairEigenvalue x y) : ℝ) ∧
      CharacterProjector.dualCodegree χ =
        ((2 * (1 + (f x / f y)^2) * pairEigenvalue x y : ℝ) : ℂ) := by
  let s := Real.sqrt (pairEigenvalue x y)
  let w (i : I) := evenRow x y i + s * oddRow x y i
  have sqs : s^2 = pairEigenvalue x y := Real.sq_sqrt (eigenvalue_pos two odd ne pair sd).le
  have unit : w (fusionUnitClass ℂ) = 1 := by
    have off := not_or.mp (mt (odd_support two odd pair (fusionUnitClass ℂ)).mpr
      (not_not.mpr (γ).degree_unit))
    simp [w,even_unit ne sd,oddRow,off.1,off.2]
  have hm (a b : I) : w a * w b = ∑ k, N a b k * w k := by
    simp only [w,mul_add,mul_left_comm _ s,sum_add_distrib,← mul_sum,
      even_product two odd ne pair sd,odd_product two odd ne pair sd,← sqs]
    ring
  let e := (Fintype.equivFin I).symm
  obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table e (fun i => (w (e i) : ℂ))
    (by simp [unit]) (fun i j => by
      rw [← Complex.ofReal_mul,hm,Complex.ofReal_sum,← Equiv.sum_comp e]
      exact sum_congr rfl fun k _ => by rw [Complex.ofReal_mul,N,Complex.ofReal_natCast]; rfl)
  have val (i : I) : χ (GrothendieckRing.of i.rep) = (w i : ℂ) := by
    simpa only [Equiv.apply_symm_apply] using hχ (e.symm i)
  have ux := even_odd_zero two odd ne pair sd
  have uy := even_at_y two odd pair
  refine ⟨χ,by simp [val,w,ux,oddRow,s],by simp [val,w,uy,oddRow,ne.symm,s,mul_comm],?_⟩
  rw [InducedUnit.dualCodegree_eq_sum_normSq]
  apply congrArg Complex.ofReal
  have expansion (i : I) : Complex.normSq (χ (GrothendieckRing.of i.rep)) =
      evenRow x y i ^ 2 + s^2 * (oddRow x y i * oddRow x y i) := by
    rw [val,Complex.normSq_ofReal]
    by_cases a : i = x
    · subst i; simp [w,ux]; ring
    by_cases b : i = y
    · subst i; simp [w,uy]; ring
    simp [w,oddRow,a,b,sq]
  simp_rw [expansion]
  rw [sum_add_distrib,← mul_sum,odd_sum _ _ ne,even_mass two odd ne pair sd,sqs]
  simp [oddRow,ne.symm]
  ring

end Perron
end CatLib.Frobenius.Tower
