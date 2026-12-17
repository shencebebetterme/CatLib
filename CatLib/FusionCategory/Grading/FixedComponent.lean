/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:30:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CoprimeTranslation
public import CatLib.FusionCategory.Grading.CoprimeCentralizer
public import CatLib.TensorCategory.Crossed.Faithful

/-! # A fixed-point obstruction for coprime factors of the adjoint subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k
local notation "γ" => fusionUniversalGrading k C
local notation "D" => FusionGrading.neutralClasses (fusionUniversalGrading k C)
local notation "U" => fusionUniversalGradingGroup k C

omit [CharZero k] in
variable (k) in
theorem universal_neutral_le (P : Sub) :
    (D) ≤ P ↔ ∀ i x : I, (B).Occurs i ((B).dual i) x → P.mem x := by
  have e := (B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion k).2
  constructor
  · intro h i x a
    exact h ((e x).mpr (.of_mem ⟨i,Set.mem_univ i,a⟩))
  intro a i hi
  apply (P.simple_rep i).mp
  refine P.isTensor.of_generated k ?_ ((e i).mp hi)
  rintro x ⟨y,_,hy⟩
  exact (P.simple_rep x).mpr (a y x hy)

include nil

omit [CharZero k] in
theorem degree_order_sum (i : I) :
    ((D).natOrder : ℝ) = ∑ j ∈ Finset.univ.filter (fun j => (γ).degree j = (γ).degree i),
      fusionFPDim k j.rep ^ 2 := by
  rw [natOrder_cast nil,(γ).fpDim_neutralClasses,← (B).componentFPDim_eq_neutral (γ)
    (fusionBasedRingData_isFusion k).2 (fusionUniversalGrading_faithful k C) ((γ).degree i),
    BasedRingData.componentFPDim,Finset.sum_filter]
  simp only [fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  rfl

/-- In a coprime splitting of the adjoint category, any nontrivial pointed
factor has a nonunit translation fixing an entire universal component. -/
theorem exists_fixed_component (P Q : Sub) (cop : P.natOrder.Coprime Q.natOrder)
    (pt : ∀ g, Q.mem g → IsTensorInvertible g.rep) (ne : Q ≠ trivial k) (split : P ⊔ Q = D) :
    ∃ (g i : I), Q.mem g ∧ g ≠ oneLabel ∧
      ∀ j, (γ).degree j = (γ).degree i → translate k g j = j := by
  have bad : ¬ (D) ≤ P := by
    intro le
    have h : Q ≤ P := le_sup_right.trans (split.le.trans le)
    exact ne ((inf_eq_right.mpr h).symm.trans (inf_of_coprime nil P Q cop))
  rw [universal_neutral_le] at bad
  push Not at bad
  obtain ⟨i,x,h,out⟩ := bad
  obtain ⟨g,gQ,ng,fix⟩ := exists_fixed_of_mixed_square nil P Q cop pt h
    ((universal_neutral_le k _).mp split.ge i x h) out
  refine ⟨g,i,gQ,ng,fun j e => ?_⟩
  obtain ⟨z,hz⟩ := (((B).isTransitive_of_unital (fusionBasedRingData_isFusion k).2) i j).2
  refine fixed_on_join_orbit nil P Q cop pt gQ fix ?_ hz
  rw [split]
  change (γ).degree z = 1
  exact mul_right_cancel (((γ).mul_degree z i j hz).symm.trans (e.trans (one_mul _).symm))

/-- If each fixed simple has squared dimension divisible by the square
of the order of Q, then Q cannot be a nontrivial coprime pointed factor
of the adjoint category. -/
theorem no_fixed_square_split (P Q : Sub) (cop : P.natOrder.Coprime Q.natOrder)
    (pt : ∀ g, Q.mem g → IsTensorInvertible g.rep) (ne : Q ≠ trivial k)
    (div : ∀ g i : I, Q.mem g → g ≠ oneLabel → translate k g i = i →
      ∃ n : ℕ, fusionFPDim k i.rep ^ 2 = ((Q.natOrder ^ 2 * n : ℕ) : ℝ)) :
    P ⊔ Q ≠ D := by
  intro split
  obtain ⟨g,i,hg,ng,fix⟩ := exists_fixed_component nil P Q cop pt ne split
  let s := Finset.univ.filter (fun j => (γ).degree j = (γ).degree i)
  have h (j : I) (hj : j ∈ s) := div g j hg ng (fix j (Finset.mem_filter.mp hj).2)
  choose! n hn using h
  have d : (D).natOrder = Q.natOrder ^ 2 * ∑ j ∈ s, n j := by
    apply Nat.cast_injective (R := ℝ)
    rw [degree_order_sum nil i,Finset.mul_sum,Nat.cast_sum]
    exact Finset.sum_congr rfl hn
  rw [← split,order_sup_of_coprime nil P Q cop,pow_two,mul_assoc,mul_comm Q.natOrder] at d
  have a : Q.natOrder ∣ P.natOrder := ⟨_,Nat.eq_of_mul_eq_mul_right (natOrder_pos nil Q) d⟩
  exact ne ((natOrder_one nil _).mp (Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd a (dvd_refl _))))

end CatLib.ClosedSimpleClasses
