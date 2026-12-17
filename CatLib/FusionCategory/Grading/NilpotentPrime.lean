/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TransparentStabilizer
public import CatLib.FusionCategory.Grading.PointedCentralizer

/-! # Prime order and proper Tannakian subcategories in a nilpotent category -/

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

include nil in
omit [CharZero k] in
theorem adjoint_lt (Q : Sub) (ne : Q ≠ trivial k) : Q.adjoint < Q := by
  apply lt_of_le_of_ne Q.adjoint_le_self
  intro eq
  have le : Q.property ≤ adjointSubcategory Q.property := by rw [← property_adjoint,eq]
  have bound (n : ℕ) : Q.property ≤ tensorUpperCentral n := by
    induction n with
    | zero => exact le_top
    | succ n ih => exact le.trans (adjointSubcategory_mono ih)
  obtain ⟨n,h⟩ := nil
  exact ne (le_antisymm ((property_le_iff ..).mp fun X hx =>
    (trivial_property X).mpr ((h X).mp (bound n X hx))) Q.trivial_le)

include nil in
/-- A prime-order subcategory of a nilpotent category is pointed, without
appealing to the general theorem on prime-power dimensions. -/
theorem pointed_of_prime_order (Q : Sub) (prime : Q.natOrder.Prime)
    (i : I) (hi : Q.mem i) : IsTensorInvertible i.rep := by
  have lt := adjoint_lt nil Q (fun e => prime.ne_one ((natOrder_one nil _).mpr e))
  have d := (Nat.dvd_prime prime).mp (natOrder_dvd nil lt.le)
  have eq := (natOrder_one nil _).mp (d.resolve_right (natOrder_strictMono nil lt).ne)
  apply (tensor_dual_trivial_iff_invertible (k := k) i.rep).mp
  apply (trivial_property _).mp
  rw [← eq,property_adjoint]
  exact fun _ _ _ closed => closed _ ⟨i.rep,(Q.simple_rep _).mpr hi,inferInstance,⟨Iso.refl _⟩⟩

end CatLib.ClosedSimpleClasses

namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ClosedSimpleClasses.fusionCategory

/-- A symmetric nilpotent category of composite order has a nontrivial proper
Tannakian subcategory. Use the even part or a prime-index step. -/
theorem exists_proper_tannakian {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Category* C] [FusionCategory k C] [SymmetricCategory C] [Fintype (SimpleClass C)]
    (nil : IsNilpotentFusion C) (large : 1 < (⊤ : ClosedSimpleClasses k C).natOrder)
    (comp : ¬ (⊤ : ClosedSimpleClasses k C).natOrder.Prime) :
    ∃ S : ClosedSimpleClasses k C, IsTannakian k S.Category ∧
      1 < S.natOrder ∧ S.natOrder < (⊤ : ClosedSimpleClasses k C).natOrder := by
  let := BraidedFusionCategory.ofExisting k C
  let U := (⊤ : ClosedSimpleClasses k C)
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k C
  rcases (p.grading k).neutral_eq_top_or_twice_fpDim with all | twice
  · have tan : IsTannakian k C := by
      apply IsPositiveSymmetricOver.isTannakian
      intro i
      have hi : (p.grading k).neutralClasses.mem i := by rw [all]; trivial
      exact p.dimension_neutral k hp (((p.grading k).component_simple_rep 1 i).mpr hi)
    obtain ⟨S,r,_,hr,h⟩ := ClosedSimpleClasses.exists_prime_index nil U
      (fun e => large.ne' ((ClosedSimpleClasses.natOrder_one nil U).mpr e))
    have pos := ClosedSimpleClasses.natOrder_pos nil S
    refine ⟨S,IsTannakian.of_braided k S.property.ι tan,lt_of_le_of_ne pos ?_,?_⟩
    · intro e
      apply comp
      change U.natOrder.Prime
      rwa [h,← e,one_mul]
    · change S.natOrder < U.natOrder
      rw [h]
      exact lt_mul_of_one_lt_right pos hr.one_lt
  let S := (p.grading k).neutralClasses
  have h : U.natOrder = 2 * S.natOrder := by
    rw [← ClosedSimpleClasses.fpDim_top,← ClosedSimpleClasses.natOrder_cast nil,
      ← ClosedSimpleClasses.natOrder_cast nil] at twice
    exact_mod_cast twice
  have pos := ClosedSimpleClasses.natOrder_pos nil S
  refine ⟨S,p.neutral_isTannakian_over k hp,lt_of_le_of_ne pos ?_,?_⟩
  · intro e
    apply comp
    change U.natOrder.Prime
    rw [h,← e,mul_one]
    exact Nat.prime_two
  · change S.natOrder < U.natOrder
    rw [h]
    exact lt_mul_of_one_lt_left pos (by decide)

end CatLib
