/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:01:17 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.DimensionPair

/-! # Integral coordinates on the four nonunit dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)


variable (C) in
/-- The four simple labels other than the tensor unit. -/
abbrev Nonunit := {i : SimpleClass C // i ≠ fusionUnitClass (C := C) ℂ}

omit [Fintype (SimpleClass C)] in
theorem perron_entry (i : I) : d (of i.rep) = (fusionFPDim ℂ i.rep:ℂ) := by
  rw [RingHom.comp_apply,fusionFPCharacter_of]
  rfl

namespace Frame
variable (S : Frame C)

include S in
theorem nonunit_card : Fintype.card (Nonunit C) = 4 := by
  change Fintype.card {i : I // ¬ i = o} = 4
  simp [Fintype.card_subtype_compl (· = (o)),S.rank]

include S in
theorem entry_mem (i : I) : (fusionFPDim ℂ i.rep:ℂ) ∈ K :=
  fp_mem_dimensionField S.rank S.irr i

def coords {x : ℂ} (mem : x ∈ K) (int : IsIntegral ℤ x) :
    IntegerCoordinates S.c x (S.τ x) :=
  (integerCoordinates S.pair S.sf S.large S.radical S.anti mem int).some

def value (i : I) := (S.τ (fusionFPDim ℂ i.rep:ℂ)).re

theorem value_eq (i : I) : (S.value i:ℂ) = S.τ (fusionFPDim ℂ i.rep:ℂ) :=
  Complex.conj_eq_iff_re.mp (dimensionField_conjugates_real C ⟨_,S.entry_mem i⟩ S.σ)

theorem other_entry (i : I) : S.other (of i.rep) = (S.value i:ℂ) := by
  rw [other,RingHom.comp_apply,perron_entry,S.value_eq]
  rfl

omit [Fintype (SimpleClass C)] in
theorem entry_integer (i : I) : IsIntegral ℤ (fusionFPDim ℂ i.rep:ℂ) := by
  exact (fusionFPDim_isIntegral ℂ i.rep).map Complex.ofRealHom.toIntAlgHom

theorem value_ne (i : I) (hi : i ≠ o) : fusionFPDim ℂ i.rep ≠ S.value i := by
  intro h
  have e := (S.value_eq i).symm.trans (congrArg Complex.ofReal h.symm)
  obtain ⟨z,hz⟩ := quadratic_fixed_integer S.pair (S.entry_mem i) (entry_integer i) e
  apply perfect_irrational_of_degree S.rank S.perfect S.degree.ge i hi
  exact ⟨z,by push_cast; exact_mod_cast hz⟩

def coeff (i : I) := (S.coords (S.entry_mem i) (entry_integer i)).coeff

theorem coeff_eq (i : I) :
    fusionFPDim ℂ i.rep - S.value i = (S.coeff i:ℝ)*Real.sqrt S.c := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,S.value_eq,Complex.ofReal_mul,Complex.ofReal_intCast]
  exact (S.coords (S.entry_mem i) (entry_integer i)).difference

theorem coeff_nonzero (i : I) (hi : i ≠ o) : S.coeff i ≠ 0 := by
  intro e
  have w := S.coeff_eq i
  rw [e,Int.cast_zero,zero_mul] at w
  exact S.value_ne i hi (sub_eq_zero.mp w)

theorem radical_ne : (Real.sqrt S.c:ℂ) ≠ 0 := by
  have pos : 0 < (S.c:ℝ) := Nat.cast_pos.mpr (by have := S.five; omega)
  exact_mod_cast (Real.sqrt_pos.mpr pos).ne'

theorem coeff_unit : S.coeff o = 0 := by
  have e := S.coeff_eq o
  have w : S.value o = 1 := by
    rw [value,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,
      Complex.ofReal_one,map_one,Complex.one_re]
  rw [w,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,sub_self] at e
  have p := S.five
  have pos : 0 < (S.c:ℝ) := Nat.cast_pos.mpr (by omega)
  exact_mod_cast ((mul_eq_zero.mp e.symm).resolve_right (Real.sqrt_pos.mpr pos).ne')


end Frame

/-- A quadratic coordinate vector of two real orthogonal characters
has squared length equal to the trace divided by the discriminant. -/
theorem coeff_mass {c : ℕ} (P : ConjugatePair c) (χ ψ : R) (ne : χ ≠ ψ)
    (hχ : dualCodegree χ = P.hi) (hψ : dualCodegree ψ = P.lo)
    (rχ : ∀ i : I, conj (χ (of i.rep)) = χ (of i.rep))
    (rψ : ∀ i : I, conj (ψ (of i.rep)) = ψ (of i.rep))
    (b : I → ℤ) (diff : ∀ i : I,
      χ (of i.rep) - ψ (of i.rep) = (b i:ℂ)*(Real.sqrt c:ℂ)) :
    (P.trace:ℤ) = (c:ℤ)*∑ i : I, b i^2 := by
  have x := cross_character χ χ
  have y := cross_character ψ ψ
  have z := cross_character χ ψ
  simp only [rχ,ite_true,hχ] at x
  simp only [rψ,ite_true,hψ] at y
  simp only [rψ,ite_eq_right ne] at z
  have tr : (P.trace:ℂ) = (P.hi:ℂ)+(P.lo:ℂ) := by exact_mod_cast P.sum
  have r : (Real.sqrt c:ℂ)^2 = (c:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg c)
  have mass : (P.trace:ℂ) = ∑ i : I, (χ (of i.rep) - ψ (of i.rep))^2 := by
    rw [tr,← x,← y]
    have hz : ∑ i : I, 2 * (χ (of i.rep) * ψ (of i.rep)) = 0 := by
      rw [← Finset.mul_sum,z,mul_zero]
    rw [← sub_zero (_+_),← hz,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [diff,mul_pow,r,← Finset.sum_mul] at mass
  rw [mul_comm] at mass
  exact_mod_cast mass

namespace Frame
variable (S : Frame C)

theorem trace_eq :
    (S.P.trace:ℤ) = (S.c:ℤ)*∑ i : Nonunit C, S.coeff i.val ^ 2 := by
  have t := coeff_mass S.P d S.other S.distinct.symm (by rw [fp_codegree,S.top])
    S.other_codegree (by intro i; rw [perron_entry,Complex.conj_ofReal])
    (by intro i; rw [S.other_entry,Complex.conj_ofReal]) S.coeff
    (by intro i; rw [perron_entry,S.other_entry]; exact_mod_cast S.coeff_eq i)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (o),S.coeff_unit] at t
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using t

theorem trace_div : S.c ∣ S.P.trace := by
  exact_mod_cast (show (S.c:ℤ) ∣ (S.P.trace:ℤ) from ⟨_,S.trace_eq⟩)

theorem trace_lower : 4*S.c ≤ S.P.trace := by
  have t : 4 ≤ ∑ i : Nonunit C, S.coeff i.val ^2 := by
    have a (i : Nonunit C) (_ : i ∈ Finset.univ) : (1:ℤ) ≤ S.coeff i.val ^2 :=
      Int.add_one_le_of_lt (sq_pos_of_ne_zero (S.coeff_nonzero i.val i.property))
    simpa [S.nonunit_card] using Finset.sum_le_sum a
  have h := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℤ) S.c)
  rw [← S.trace_eq,mul_comm] at h
  exact_mod_cast h

end Frame

end CatLib.RankFive.Quadratic
