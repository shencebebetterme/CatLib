/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:31:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FixedComponent
public import CatLib.FusionCategory.Grading.HallReduction
public import Mathlib.GroupTheory.Nilpotent

/-! # Prime Hall factors and the universal grading -/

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

include nil

omit [CharZero k] in
theorem order_of_grading {G : Type*} [Group G] [Fintype G] (d : FusionGrading k C G)
    (full : Function.Surjective d.degree) :
    (⊤ : Sub).natOrder = Fintype.card G * d.neutralClasses.natOrder := by
  have eq := d.faithful_iff_fpDim.mp full
  rw [← fpDim_top,← natOrder_cast nil,← natOrder_cast nil] at eq
  exact_mod_cast eq

omit [CharZero k] in
theorem exists_of_universal_index {n : ℕ} (h : n ∣ Nat.card (U)) :
    ∃ S : Sub, (⊤ : Sub).natOrder = S.natOrder * n := by
  let : Finite (U) := fusionUniversalGradingGroup_finite k C
  let : IsMulCommutative (U) := (B).faithfulGrading_isMulCommutative
    (fusionBasedRingData_isFusion k).2 (γ) (fusionUniversalGrading_faithful k C)
    (fusionClassBasis_comm k)
  obtain ⟨H,idx,normal⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card h
  let f := QuotientGroup.mk' H
  let d : FusionGrading k C ((U) ⧸ H) :=
    ⟨f ∘ (γ).degree, fun i j l m => (congrArg f ((γ).mul_degree i j l m)).trans (map_mul ..)⟩
  let := Fintype.ofFinite ((U) ⧸ H)
  refine ⟨d.neutralClasses,?_⟩
  have e := order_of_grading nil d ((QuotientGroup.mk'_surjective H).comp
    (fusionUniversalGrading_faithful k C))
  rwa [← Nat.card_eq_fintype_card,← H.index_eq_card,idx,mul_comm] at e

/-- A prime order pointed Hall factor with the fixed-simple divisibility
property has a complement. The construction is a quotient grading. -/
theorem prime_complement (proper : ∀ S : Sub, S < ⊤ → S.HasHallFactors)
    (Q : Sub) (prime : Q.natOrder.Prime) (pt : ∀ g, Q.mem g → IsTensorInvertible g.rep)
    (m : ℕ) (cop : m.Coprime Q.natOrder) (size : (⊤ : Sub).natOrder = m * Q.natOrder)
    (div : ∀ g i : I, Q.mem g → g ≠ oneLabel → translate k g i = i →
      ∃ n : ℕ, fusionFPDim k i.rep ^ 2 = ((Q.natOrder ^ 2 * n : ℕ) : ℝ)) :
    ∃ P : Sub, P.natOrder = m := by
  let : Finite (U) := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (U)
  have total := order_of_grading nil (γ) (fusionUniversalGrading_faithful k C)
  have ne : Q ≠ trivial k := fun h => prime.ne_one ((natOrder_one nil _).mpr h)
  by_cases dvd : Q.natOrder ∣ Fintype.card (U)
  · obtain ⟨P,h⟩ := exists_of_universal_index nil (C := C) (k := k)
      (by rwa [Nat.card_eq_fintype_card] : Q.natOrder ∣ Nat.card (U))
    exact ⟨P,Nat.eq_of_mul_eq_mul_right prime.pos (h.symm.trans size)⟩
  have sub : Q ≤ D := le_of_coprime_index nil le_top le_top
    (total.trans (mul_comm ..)) (prime.coprime_iff_not_dvd.mpr dvd)
  have lt : (D) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h] at total
    have one : Fintype.card (U) = 1 := Nat.eq_of_mul_eq_mul_right (natOrder_pos nil _)
      (total.symm.trans (one_mul _).symm)
    let := Fintype.card_le_one_iff_subsingleton.mp one.le
    have e : (⊤ : ObjectProperty C) ≤ adjointSubcategory ⊤ := by
      rw [← fusionUniversalGrading_neutral k C]
      exact fun _ _ _ _ => Subsingleton.elim _ _
    have all (r : ℕ) : (⊤ : ObjectProperty C) ≤ tensorUpperCentral r := by
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact e.trans (adjointSubcategory_mono ih)
    obtain ⟨r,hr⟩ := nil
    exact ne (le_antisymm ((property_le_iff ..).mp fun X _ =>
      (trivial_property X).mpr ((hr X).mp (all r X True.intro))) Q.trivial_le)
  obtain ⟨a,ha⟩ := natOrder_dvd nil sub
  rw [mul_comm] at ha
  have a_dvd : a ∣ m := by
    refine ⟨Fintype.card (U),Nat.eq_of_mul_eq_mul_right prime.pos ?_⟩
    rw [← size,total,ha]
    ring
  have ac := cop.of_dvd_left a_dvd
  obtain ⟨P,le,hp⟩ := proper (D) lt a Q.natOrder ac ha
  have c : P.natOrder.Coprime Q.natOrder := hp.symm ▸ ac
  exact (no_fixed_square_split nil P Q c pt ne div
    (hall_sup nil le sub c (by rw [hp,ha]))).elim

end CatLib.ClosedSimpleClasses
