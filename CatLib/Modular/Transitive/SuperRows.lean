/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:17:34 +08:00
-/
module

public import CatLib.Modular.Transitive.Fermion

/-! # Squared dimensions distinguish the fermion orbits -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
variable (B : OddLine C) (h : Moves r)
set_option backward.isDefEq.respectTransparency false

theorem total_ne_zero (r : RibbonStructure C) : (∑ i : L, ribbonSimpleDimension r i ^ 2) ≠ 0 :=
  sphericalGlobalDimension_ne_zero _ r.isSpherical

namespace OddLine
include B

variable (r) in
theorem norm_row (i : L) :
    ∑ a : L, S i a * conj (S i a) = D := by
  rw [B.orthogonal,ite_eq_left rfl,ite_eq_right (B.free i),add_zero]

theorem parallel {i j : L} {c : ℂ} (nc : c ≠ 0)
    (e : ∀ a : L, S i a = c * S j a) : i = j ∨ B.flip i = j := by
  by_contra! n
  have a := B.orthogonal r i j
  simp only [e,mul_assoc,← Finset.mul_sum,B.norm_row,ite_eq_right n.1,ite_eq_right n.2,add_zero] at a
  exact mul_ne_zero nc (total_ne_zero r) a

theorem same_row {i j : L} (e : ∀ a : L, S i a / d i = S j a / d j) :
    i = j ∨ B.flip i = j := by
  have n := ribbonSimpleDimension_ne_zero r
  apply B.parallel (div_ne_zero (n i) (n j))
  intro a
  rw [div_mul_eq_mul_div,eq_div_iff (n j)]
  exact ((div_eq_div_iff (n i) (n j)).mp (e a)).trans (mul_comm _ _)

end OddLine

namespace Moves
include h

omit [Fintype (SimpleClass C)] in
theorem link (i : L) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j, S i j = σ (d j) * d i := by
  obtain ⟨σ,e⟩ := h i
  exact ⟨σ,fun j => by rw [e,div_mul_cancel₀ _ (ribbonSimpleDimension_ne_zero r _)]⟩

theorem real (i j : L) : conj (S i j) = S i j := by
  obtain ⟨σ,e⟩ := h.link i
  rw [e,map_mul]
  exact congrArg₂ (· * ·) (sphericalDimension_galois_real _ r.isSpherical σ _)
    (sphericalDimension_real _ r.isSpherical _)

include B

theorem row (i : L) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    (∀ j, S i j = σ (d j) * d i) ∧ σ D = D / d i^2 := by
  obtain ⟨σ,e⟩ := h.link i
  refine ⟨σ,e,?_⟩
  rw [eq_div_iff (pow_ne_zero 2 (ribbonSimpleDimension_ne_zero r i)),map_sum,Finset.sum_mul]
  refine Eq.trans ?_ (B.norm_row r i)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow,h.real,e,← sq,mul_pow]

theorem squares {i j : L} (eq : d i ^ 2 = d j ^ 2) : i = j ∨ B.flip i = j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · apply B.parallel (r := r) one_ne_zero
    intro a
    obtain ⟨σ,w⟩ := h.link a
    rw [one_mul,sMatrix_swap r i,sMatrix_swap r j,w,w,e]
  apply B.parallel (r := r) (neg_ne_zero.mpr one_ne_zero)
  intro a
  obtain ⟨σ,w⟩ := h.link a
  rw [sMatrix_swap r i,sMatrix_swap r j,w,w,e,map_neg,neg_mul,neg_one_mul]

theorem orbit_squares (i j : L) :
    d i ^ 2 = d j ^ 2 ↔ i = j ∨ B.flip i = j := by
  refine ⟨h.squares B,?_⟩
  rintro (rfl|rfl)
  · rfl
  rw [B.dimension,mul_pow,sq_eq_one_iff.mpr (B.sign r),one_mul]

end Moves

end CatLib.Transitive
